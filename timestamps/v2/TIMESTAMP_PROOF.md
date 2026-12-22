# Cryptographic Timestamp Proof — paper_mcf-all-times-uniqueness (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mcf-all-times-uniqueness (v2)`
- **Proof Package Generated:** `2026-12-22 20:50:37 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `942d0d3db6bc80d1eb40d42117c9269c9c6a71199d06bbd4c1e14db721b53e8c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:35 UTC** (signed by DigiCert, serial `0x45CDA07F122F72188637293F5636A4B2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mcf_all_times_uniqueness_v2.pdf` | 874,111 | `59cdc1fcdce23abb450ce0a77dafd1574407a4df4b8b0c5576cc58f38be95701` |
| `mcf_all_times_uniqueness_v2.tex` | 169,196 | `a1eab1ffb42da86a7b4c166eba1a5c2bef1ef800e4ed1b344427be19ecc45c42` |
| `mcf_all_times_uniqueness_v2_source.zip` | 48,469 | `f4e5d121c89e76efa57368bd518ba995b1f209ec5aa681ce529897b81252c6de` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `942d0d3db6bc80d1eb40d42117c9269c9c6a71199d06bbd4c1e14db721b53e8c`) at **`2026-12-22 20:50:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mcf_all_times_uniqueness_v2.pdf.tsr` certifies `mcf_all_times_uniqueness_v2.pdf` (SHA-256 `59cdc1fcdce23abb450ce0a77dafd1574407a4df4b8b0c5576cc58f38be95701`) at **`2026-12-22 20:50:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `942d0d3db6bc80d1eb40d42117c9269c9c6a71199d06bbd4c1e14db721b53e8c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mcf_all_times_uniqueness_v2.pdf.ots` certifies `mcf_all_times_uniqueness_v2.pdf` (SHA-256 `59cdc1fcdce23abb450ce0a77dafd1574407a4df4b8b0c5576cc58f38be95701`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542499
- **GitHub:** https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542499`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_mcf-all-times-uniqueness`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mcf_all_times_uniqueness_v2.pdf` and `mcf_all_times_uniqueness_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
