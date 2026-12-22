# Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/MNBTL.PQWVV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25542499  
**Hexagon:** [hexagon:2612.03106](https://hexagonmath.org/2612.03106)  
**Zenodo Concept DOI:** [10.5281/zenodo.25308404](https://doi.org/10.5281/zenodo.25308404)

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companions (`lean/`, `comparator/`, and `lean_tauceti/`) for *Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow*.

## Summary

For every bounded almost-regular mean curvature flow in three-dimensional Euclidean space starting from a smooth compact connected embedded surface — including the innermost flow, the outermost flow, and any non-fattening level-set flow — we prove that the backward tangent flow is unique in fixed ambient coordinates at every singular point and every singular time, even after earlier neck-pinches or topological changes, without assuming that the round cylinder is the only shrinker with a cylindrical end. The main tool is a graphical pseudolocality theorem for weak flows in curved metrics proved directly without Nash embedding, yielding polynomial convergence rates, smooth graphical convergence on slowly growing rescaled balls, two-sided isolation of compact singularities, and the corresponding theorems in complete bounded-geometry Riemannian three-manifolds whenever every tangent flow is smooth with multiplicity one and separated ends.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/mcf_all_times_uniqueness_v2.pdf` | Frozen `v2` manuscript PDF (31 pages) |
| `paper/mcf_all_times_uniqueness_v2.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) core formalization (`8` unconditional core engines + `2` constructive consistency witnesses + `6` conditional assembly templates = `16` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) for `lean/` |
| `lean_tauceti/` | Extended companion module (`30` unconditional `PROVED` theorems across `4` standalone modules, `0` custom axioms, built on pinned `TauCeti` `040e460d`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mcf-all-times-uniqueness/tree/v1.14/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 16 checked statements are proved unconditionally (eight groups of general estimates about numbers, functions, and measures, which the proofs of the main theorems use, and two consistency checks of the inputs), and 6 (abstract versions of Theorems 1.1–1.4 and Proposition 4.1, and their combination) are proved from cited regularity and uniqueness results and estimates for the flows that this paper proves by hand, which for Theorem 1.1 and Proposition 4.1 already contain the derivative bounds and the vanishing error modulus, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, and Proposition 4.1 are not formalized as stated.

In more detail:

- **Pure-Mathlib core (`lean/` & `comparator/` — `16` mapped declarations, `0` custom axioms):** Verifies `8` unconditional quantitative and measure-theoretic core engines and `2` constructive consistency witnesses from Lean's three standard axioms alone, together with `6` abstract metric-space assembly templates parameterized by explicit typed interfaces for the flow-level and cited inputs; checked with `lake comparator` using `nanoda 0.4.32`.
- **Extended companion module (`lean_tauceti/` — `30` unconditional `PROVED` theorems, `0` custom axioms):** Builds from the same three standard axioms on pinned `TauCeti` (`040e460d`), covering Riemannian geodesic normal coordinates, smooth compactly supported radial cutoffs and shrinking-sphere barriers, all-endpoint Brakke measure uniqueness, and 2D Gagliardo–Nirenberg interpolation and Huisken monotonicity identities.
- **Notation bridge:** In the Lean files, `mu` (`μ`) corresponds to the paper's `zeta` (`ζ`) (`Lean mu = paper zeta`).
- **Scope boundary:** The geometric flow arguments, varifold calculus, Schauder estimates, and cited regularity inputs remain in the paper.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean_tauceti/README.md`](lean_tauceti/README.md), and [`lean_tauceti/AUDIT.md`](lean_tauceti/AUDIT.md) for verification instructions and theorem-by-theorem maps.

## How to Verify

```bash
cd lean
lake build
```

For the comparator check, see [`comparator/README.md`](comparator/README.md). For the extended companion module, see [`lean_tauceti/README.md`](lean_tauceti/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companions, comparator configuration, and repository documentation (`lean/`, `comparator/`, `lean_tauceti/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
