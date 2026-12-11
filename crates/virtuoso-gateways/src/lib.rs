use std::collections::HashMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use tinfoil::async_openai::config::OpenAIConfig;
use tinfoil::chat::{ChatCompletionRequestUserMessageArgs, CreateChatCompletionRequestArgs, ReasoningEffort};
use tokio::sync::Mutex;

pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferRequest {
    pub session_id: u64,
    pub job_id: u64,
    pub endpoint_id: u32,
    pub model_id: u32,
    pub max_tokens: u64,
    pub prompt: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct InferResponse {
    pub tokens_consumed: u64,
    pub ok: bool,
    pub response: Vec<u8>,
}

pub trait InferenceGateway: Send + Sync + 'static {
    fn infer<'a>(&'a self, req: InferRequest) -> BoxFuture<'a, InferResponse>;
    fn close_session(&self, _session_id: u64) {}
}

pub struct MockGateway {
    pub echo: bool,
}

impl MockGateway {
    pub fn new() -> Self {
        Self { echo: true }
    }
}

impl Default for MockGateway {
    fn default() -> Self {
        Self::new()
    }
}

impl InferenceGateway for MockGateway {
    fn infer<'a>(&'a self, req: InferRequest) -> BoxFuture<'a, InferResponse> {
        Box::pin(async move {
            let prompt_tokens = (req.prompt.len() as u64).div_ceil(4).max(1);
            let completion_tokens = req.max_tokens.min(32);
            let tokens_consumed = prompt_tokens + completion_tokens;
            let mut response = b"mock:".to_vec();
            if self.echo {
                response.extend_from_slice(&req.prompt);
            }
            InferResponse { tokens_consumed, ok: true, response }
        })
    }
}

pub const ALLOWED_TINFOIL_MODEL: &str = "inkling-2-small";

pub struct TinfoilGateway {
    max_prompt_bytes: usize,
    api_key: String,
    sessions: Arc<Mutex<HashMap<u64, tinfoil::Client>>>,
}

impl TinfoilGateway {
    pub fn new(api_key: String, max_prompt_bytes: usize) -> Self {
        Self {
            max_prompt_bytes,
            api_key,
            sessions: Arc::new(Mutex::new(HashMap::new())),
        }
    }

    async fn session_client(&self, session_id: u64) -> Result<tinfoil::Client, String> {
        if let Some(c) = self.sessions.lock().await.get(&session_id).cloned() {
            return Ok(c);
        }
        let cfg = OpenAIConfig::new().with_api_key(self.api_key.clone());
        let client = tinfoil::Client::connect(cfg)
            .await
            .map_err(|e| format!("tinfoil attest/connect failed: {}", e))?;
        self.sessions.lock().await.insert(session_id, client.clone());
        Ok(client)
    }
}

impl InferenceGateway for TinfoilGateway {
    fn infer<'a>(&'a self, req: InferRequest) -> BoxFuture<'a, InferResponse> {
        Box::pin(async move {
            if req.endpoint_id != 1 || req.model_id != 1 {
                return InferResponse { tokens_consumed: 0, ok: false, response: b"disallowed model".to_vec() };
            }
            let model_name = ALLOWED_TINFOIL_MODEL;
            if req.prompt.len() > self.max_prompt_bytes {
                return InferResponse { tokens_consumed: 0, ok: false, response: b"prompt too large".to_vec() };
            }
            let Ok(prompt_str) = std::str::from_utf8(&req.prompt) else {
                return InferResponse { tokens_consumed: 0, ok: false, response: b"invalid utf8 prompt".to_vec() };
            };
            let client = match self.session_client(req.session_id).await {
                Ok(c) => c,
                Err(_) => return InferResponse { tokens_consumed: 0, ok: false, response: b"attestation failed".to_vec() },
            };
            let msg = match ChatCompletionRequestUserMessageArgs::default().content(prompt_str).build() {
                Ok(m) => m.into(),
                Err(_) => return InferResponse { tokens_consumed: 0, ok: false, response: b"bad prompt".to_vec() },
            };
            let max_out = req.max_tokens.min(u32::MAX as u64) as u32;
            let chat_req = match CreateChatCompletionRequestArgs::default()
                .model(model_name)
                .reasoning_effort(ReasoningEffort::Low)
                .max_completion_tokens(max_out)
                .messages([msg])
                .build()
            {
                Ok(r) => r,
                Err(_) => return InferResponse { tokens_consumed: 0, ok: false, response: b"bad request".to_vec() },
            };
            match client.chat().create(chat_req).await {
                Ok(resp) => {
                    let text = resp
                        .choices
                        .first()
                        .and_then(|c| c.message.content.as_deref())
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .unwrap_or("(empty content: token budget spent during reasoning)");
                    let tokens_consumed = resp
                        .usage
                        .map(|u| u.total_tokens as u64)
                        .unwrap_or_else(|| (req.prompt.len() as u64).div_ceil(3) + req.max_tokens);
                    InferResponse {
                        tokens_consumed,
                        ok: true,
                        response: text.as_bytes().to_vec(),
                    }
                }
                Err(_) => InferResponse {
                    tokens_consumed: 0,
                    ok: false,
                    response: b"tinfoil infer error".to_vec(),
                },
            }
        })
    }

    fn close_session(&self, session_id: u64) {
        let sessions = self.sessions.clone();
        tokio::spawn(async move {
            sessions.lock().await.remove(&session_id);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn mock_gateway_returns_response() {
        let gw = MockGateway::new();
        let req = InferRequest {
            session_id: 1, job_id: 1, endpoint_id: 1, model_id: 1,
            max_tokens: 10, prompt: b"hello".to_vec(),
        };
        let resp = gw.infer(req).await;
        assert!(resp.ok);
        assert!(resp.tokens_consumed > 0);
        assert!(resp.response.starts_with(b"mock:"));
    }

    #[tokio::test]
    async fn tinfoil_only_permits_inkling2_and_bounded_prompt() {
        let gw = TinfoilGateway::new("key".into(), 16);
        let bad_ep = gw.infer(InferRequest {
            session_id: 1, job_id: 1, endpoint_id: 2, model_id: 1,
            max_tokens: 10, prompt: b"hi".to_vec(),
        }).await;
        assert!(!bad_ep.ok);

        let bad_model = gw.infer(InferRequest {
            session_id: 1, job_id: 2, endpoint_id: 1, model_id: 2,
            max_tokens: 10, prompt: b"hi".to_vec(),
        }).await;
        assert!(!bad_model.ok);

        let big = gw.infer(InferRequest {
            session_id: 1, job_id: 3, endpoint_id: 1, model_id: 1,
            max_tokens: 10, prompt: vec![b'a'; 32],
        }).await;
        assert!(!big.ok);
    }
}
