# Cryptographic Timestamp Proof — paper_mcf-all-times-uniqueness (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mcf-all-times-uniqueness (v3)`
- **Proof Package Generated:** `2026-12-24 19:38:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `edd49a5eba27df088ef88b4961afc5a491346c2db99c0a8c10063f90888217aa`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:38:11 UTC** (signed by DigiCert, serial `0xCB538EB1F6CE05B9DE3F0EE7C665C1DA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mcf_all_times_uniqueness_v3.pdf` | 876,854 | `8dacbc79f5236e8c2d5607de770218722a2b1ab83934101846a6617aeeaa384b` |
| `mcf_all_times_uniqueness_v3.tex` | 171,000 | `798784533384c97b8582711b51926d130dd446d583af97b6de6c3362f9ccdf74` |
| `mcf_all_times_uniqueness_v3_source.zip` | 49,059 | `7516b036b7dd1f2b995cddafbd766129b4748ae899949df462ddcdd779b52357` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `edd49a5eba27df088ef88b4961afc5a491346c2db99c0a8c10063f90888217aa`) at **`2026-12-24 19:38:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mcf_all_times_uniqueness_v3.pdf.tsr` certifies `mcf_all_times_uniqueness_v3.pdf` (SHA-256 `8dacbc79f5236e8c2d5607de770218722a2b1ab83934101846a6617aeeaa384b`) at **`2026-12-24 19:38:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `edd49a5eba27df088ef88b4961afc5a491346c2db99c0a8c10063f90888217aa`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mcf_all_times_uniqueness_v3.pdf.ots` certifies `mcf_all_times_uniqueness_v3.pdf` (SHA-256 `8dacbc79f5236e8c2d5607de770218722a2b1ab83934101846a6617aeeaa384b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25612353
- **GitHub:** https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25612353`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_mcf-all-times-uniqueness`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error _ssl.c:984: The handshake operation timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mcf_all_times_uniqueness_v3.pdf` and `mcf_all_times_uniqueness_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
