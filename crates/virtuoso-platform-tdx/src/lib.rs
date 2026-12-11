use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};
use dcap_qvl::collateral::CollateralClient;
use dcap_qvl::quote::Quote;
use dcap_qvl::{QuoteCollateralV3, PHALA_PCCS_URL};

#[derive(Debug)]
pub enum AttestError {
    Unavailable,
    InvalidQuote(String),
    VerificationFailed(String),
    ReportDataMismatch,
    MrtdMismatch,
    Io(std::io::Error),
}

impl From<std::io::Error> for AttestError {
    fn from(e: std::io::Error) -> Self {
        AttestError::Io(e)
    }
}

pub trait PlatformAttestor: Send + Sync {
    fn fetch_quote(&self, report_data: &[u8; 64]) -> Result<Vec<u8>, AttestError>;
}

pub struct TdxConfigfsAttestor;

impl PlatformAttestor for TdxConfigfsAttestor {
    fn fetch_quote(&self, report_data: &[u8; 64]) -> Result<Vec<u8>, AttestError> {
        let report_dir = Path::new("/sys/kernel/config/tsm/report");
        if !report_dir.is_dir() {
            return Err(AttestError::Unavailable);
        }
        let entry = report_dir.join(format!("warden-{}", std::process::id()));
        let _ = std::fs::remove_dir(&entry);
        std::fs::create_dir(&entry)?;
        let res = std::fs::write(entry.join("inblob"), report_data)
            .and_then(|_| std::fs::read(entry.join("outblob")));
        let _ = std::fs::remove_dir(&entry);
        let quote = res?;
        if quote.is_empty() {
            return Err(AttestError::InvalidQuote("empty tdx quote".into()));
        }
        Ok(quote)
    }
}

pub struct DevMockAttestor;

impl PlatformAttestor for DevMockAttestor {
    fn fetch_quote(&self, report_data: &[u8; 64]) -> Result<Vec<u8>, AttestError> {
        Ok(report_data.to_vec())
    }
}

#[derive(Debug, Clone)]
pub struct VerifiedTdxQuote {
    pub status: String,
    pub mr_td: [u8; 48],
    pub rt_mr0: [u8; 48],
    pub rt_mr1: [u8; 48],
    pub rt_mr2: [u8; 48],
    pub rt_mr3: [u8; 48],
    pub report_data: [u8; 64],
}

pub fn parse_tdx_report_data(quote_bytes: &[u8]) -> Result<[u8; 64], AttestError> {
    let quote = Quote::parse(quote_bytes).map_err(|e| AttestError::InvalidQuote(e.to_string()))?;
    let td = quote.report.as_td10().ok_or_else(|| AttestError::InvalidQuote("not a TDX report".into()))?;
    Ok(td.report_data)
}

pub fn verify_tdx_quote_offline(
    quote_bytes: &[u8],
    collateral: &QuoteCollateralV3,
    now_unix_sec: u64,
    expected_report_data: &[u8; 64],
    expected_mrtd: Option<&[u8; 48]>,
) -> Result<VerifiedTdxQuote, AttestError> {
    let verified = dcap_qvl::verify::ring::verify(quote_bytes, collateral, now_unix_sec)
        .map_err(|e| AttestError::VerificationFailed(e.to_string()))?;
    let td = verified.report.as_td10().ok_or_else(|| AttestError::InvalidQuote("not a TDX report".into()))?;
    if td.report_data != *expected_report_data {
        return Err(AttestError::ReportDataMismatch);
    }
    if let Some(mrtd) = expected_mrtd {
        if td.mr_td != *mrtd {
            return Err(AttestError::MrtdMismatch);
        }
    }
    Ok(VerifiedTdxQuote {
        status: verified.status,
        mr_td: td.mr_td,
        rt_mr0: td.rt_mr0,
        rt_mr1: td.rt_mr1,
        rt_mr2: td.rt_mr2,
        rt_mr3: td.rt_mr3,
        report_data: td.report_data,
    })
}

pub async fn verify_tdx_quote_live(
    quote_bytes: &[u8],
    expected_report_data: &[u8; 64],
    expected_mrtd: Option<&[u8; 48]>,
    pccs_url: Option<&str>,
) -> Result<VerifiedTdxQuote, AttestError> {
    let url = pccs_url.unwrap_or(PHALA_PCCS_URL);
    let client = CollateralClient::with_default_http(url)
        .map_err(|e| AttestError::VerificationFailed(e.to_string()))?;
    let collateral = client
        .fetch(quote_bytes)
        .await
        .map_err(|e| AttestError::VerificationFailed(e.to_string()))?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|_| AttestError::VerificationFailed("clock error".into()))?
        .as_secs();
    verify_tdx_quote_offline(quote_bytes, &collateral, now, expected_report_data, expected_mrtd)
}

pub async fn fetch_tdx_collateral_json(
    quote_bytes: &[u8],
    pccs_url: Option<&str>,
) -> Result<Vec<u8>, AttestError> {
    let url = pccs_url.unwrap_or(PHALA_PCCS_URL);
    let client = CollateralClient::with_default_http(url)
        .map_err(|e| AttestError::VerificationFailed(e.to_string()))?;
    let collateral = client
        .fetch(quote_bytes)
        .await
        .map_err(|e| AttestError::VerificationFailed(e.to_string()))?;
    serde_json::to_vec(&collateral).map_err(|e| AttestError::VerificationFailed(e.to_string()))
}

pub fn verify_dev_mock_quote(quote: &[u8], expected: &[u8; 64]) -> bool {
    quote.len() == 64 && quote == expected
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mock_attestor_round_trip() {
        let a = DevMockAttestor;
        let rd = [0x42u8; 64];
        let q = a.fetch_quote(&rd).unwrap();
        assert!(verify_dev_mock_quote(&q, &rd));
    }

    #[test]
    fn invalid_tdx_quote_rejected() {
        assert!(parse_tdx_report_data(&[0u8; 32]).is_err());
        assert!(!verify_dev_mock_quote(&[0u8; 32], &[0u8; 64]));
    }
}
