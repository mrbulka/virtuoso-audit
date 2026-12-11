use dcap_qvl::QuoteCollateralV3;
use serde::Serialize;

#[derive(Serialize)]
struct VerifiedJson {
    status: String,
    mr_td: String,
    rt_mr0: String,
}

pub fn verify_quote_inner(
    quote: &[u8],
    collateral_json: &[u8],
    now_sec: u64,
    expected_rd: &[u8; 64],
    dev_mock: bool,
) -> Result<Vec<u8>, String> {
    if dev_mock {
        if quote.len() == 64 && quote == expected_rd {
            let out = VerifiedJson {
                status: "DevMock".into(),
                mr_td: hex::encode([0u8; 48]),
                rt_mr0: hex::encode([0u8; 48]),
            };
            return serde_json::to_vec(&out).map_err(|e| e.to_string());
        }
        return Err("dev mock quote mismatch".into());
    }
    let collateral: QuoteCollateralV3 = serde_json::from_slice(collateral_json)
        .map_err(|e| format!("bad collateral json: {}", e))?;
    let verified = dcap_qvl::verify::rustcrypto::verify(quote, &collateral, now_sec)
        .map_err(|e| format!("dcap verify failed: {}", e))?;
    let td = verified.report.as_td10().ok_or_else(|| "not a TDX quote".to_string())?;
    if td.report_data != *expected_rd {
        return Err("TDX REPORTDATA mismatch".into());
    }
    let out = VerifiedJson {
        status: verified.status,
        mr_td: hex::encode(td.mr_td),
        rt_mr0: hex::encode(td.rt_mr0),
    };
    serde_json::to_vec(&out).map_err(|e| e.to_string())
}
