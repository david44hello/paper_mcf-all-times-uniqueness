# Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MNBTL.PQWVV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25612353  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25308404  
**Hexagon Math:** https://hexagonmath.org/2612.03106

## Abstract

Let M be a bounded almost-regular mean curvature flow in R^3 that starts from a smooth compact connected embedded surface, such as the innermost flow, the outermost flow, or any non-fattening level-set flow. At every singular point and every singular time we prove that the backward tangent flow is unique in fixed ambient coordinates even after earlier neck-pinches or topological changes. We thus settle the backward part of the tangent-flow uniqueness conjecture without assuming that the round cylinder is the only shrinker with a cylindrical end. Our main tool is a graphical pseudolocality theorem for weak flows in curved metrics that we prove directly without Nash embedding. From it we derive polynomial convergence rates, smooth graphical convergence on slowly growing rescaled balls, and two-sided isolation of compact singularities. In complete bounded-geometry Riemannian three-manifolds we establish the same results whenever every tangent flow is smooth with multiplicity one and separated ends.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v1.14/lean (checked with lake comparator using nanoda 0.4.32). 10 of 16 checked statements are proved unconditionally (eight groups of general estimates about numbers, functions, and measures, which the proofs of the main theorems use, and two consistency checks of the inputs), and 6 (abstract versions of Theorems 1.1–1.4 and Proposition 4.1, and their combination) are proved from cited regularity and uniqueness results and estimates for the flows that this paper proves by hand, which for Theorem 1.1 and Proposition 4.1 already contain the derivative bounds and the vanishing error modulus, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, and Proposition 4.1 are not formalized as stated.

## What was wrong in version 2

Version 3 repairs internal proof steps in two places while leaving all main theorems, hypotheses, constants, figures, title, and abstract unchanged:

- **One-sided parabolic Schauder estimates up to s = 0 (Lemma A.1 and Lemma A.2):** Version 2 applied interior parabolic Schauder estimates to a smooth extension past s = 0 as though the extension solved mean curvature flow for s > 0. Version 3 applies one-sided interior parabolic Schauder estimates on backward parabolic cylinders directly up to s = 0 (whose top slice is not part of the parabolic boundary), uses the bounded C^(3,α) extension past s = 0 solely for compactness, and clarifies the rotation-invariant scale covariance in Lemma A.1.
- **Terminal-slice exclusion at t = t₀ (Theorem 1.3(3) and Theorem 1.4(3)):** Version 2 relied only on closedness of the support to exclude points y ≠ x₀ on the terminal slice t = t₀. Version 3 replaces this with backward-density exclusion: any y ≠ x₀ in the neighborhood admits a fixed ball missed by the flow for all t < t₀ sufficiently close to t₀, forcing backward Gaussian density 0 and contradicting density ≥ 1 on the support.
- **Chronology footnote:** Corrected the printed `v2` release minute in Footnote 1 from `20:25 UTC` to the exact Zenodo publication minute `20:49 UTC`, and added the `v3` entry.

## Contents

- `paper/mcf_all_times_uniqueness_v3.pdf`: the paper (v3, 31 pages).
- `paper/mcf_all_times_uniqueness_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `lean_tauceti/`: extended companion Lean 4 module (30 unconditional theorems across 4 standalone modules, 0 custom axioms).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mcf-all-times-uniqueness/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_mcf-all-times-uniqueness/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mcf-all-times-uniqueness/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mcf-all-times-uniqueness/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:38:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981470** (`2026-12-24 20:16:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
