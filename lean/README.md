# MCFAllTimesUniqueness (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional Gaussian layer-cake, shrinking-sphere confinement, multi-slab margin, Chebyshev regular-slice, delayed-radius polynomial rate, empty-collar Brakke subtraction, and curved gluing core engines together with the conditional main-theorem assemblies for *Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow*.

All 8 unconditional core engines (`lem_2_1_loc_mono_algebra_and_gaussian_tails`, `thm_1_1_density_gap_point_picking_and_barriers`, `prop_4_1_diverging_slab_margins_and_junctions`, `sec_5_chebyshev_regular_slice_and_prefix_summability`, `thm_1_3_delayed_radius_and_polynomial_rates`, `thm_1_3_empty_collar_and_brakke_subtraction`, `lem_7_2_gluing_radius_shift_and_curved_forcing`, `lem_7_3_curved_capped_radii_and_curved_rates`) and 2 consistency witnesses are proved from Lean's three standard axioms alone; the 6 top-level assemblies for Theorems 1.1–1.4, Proposition 4.1, and the Sections 2–7 pipeline are proved conditional on explicit typed geometric-analysis interfaces (`Defs/Core.lean`) with zero custom axioms.

See `WHAT_TO_READ.md` for the full scope guide, cited external sources, route differences, and verification record, and `CLAIM_MAP.tsv` for the declaration-to-paper table.

## How to Verify

Install Lean `v4.35.0` (via `elan`) and Mathlib `v4.35.0` cache, then run from `lean/`:

```sh
lake build MCFAllTimesUniqueness && lake env lean PrintAxioms.lean
```

A clean run completes with exit code `0`, zero errors, zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 16 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
