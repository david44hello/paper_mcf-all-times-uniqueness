# What to Read — `MCFAllTimesUniqueness`

This guide describes the Lean `v4.35.0` (`module` mode, Mathlib `v4.35.0`) formalization accompanying *Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow*.

## 1. What Is Proved Unconditionally (8 Core Engines, Lean Standard Axioms Alone)

All 8 declarations below are proved directly in Pure Mathlib with zero external interfaces and zero custom axioms:

1. **`lem_2_1_loc_mono_algebra_and_gaussian_tails`** (`Proofs/GaussianTails.lean`; Section 2.2 Lemma 2.1, Section 5 Lemma 5.1(3), Section 7.1 Lemma 7.1):
   - Localized monotonicity completing-the-square Cauchy–Schwarz absorption `4 χ ρ ⟨g_χ, H + x^⊥/(2Δ)⟩ ≤ (1/2) χ² ρ ‖H + x^⊥/(2Δ)‖² + 8 ρ ‖g_χ‖²`.
   - Annulus exponential gap `9/64 > 1/10`: uniform constants `C_k > 0` with `s^{-k} e^{-9/(64 s)} ≤ C_k e^{-1/(10 s)}` for all `s > 0`.
   - Genuine Mathlib `MeasureTheory` layer-cake bounds for arbitrary Borel measures `μ` on `ℝ³` obeying `μ(cl(B_r(y))) ≤ Λ r²`: exact sharp Euclidean cutoff-free tail `(Λ / π)(1 + 9/(64 t)) e^{-9/(64 t)}`, general rescaled tail `Λ (4 + R²) e^{-R²/4}`, uniform interior curvature absorption `8 Λ / π`, and universal polynomial Gaussian moments `C_m Λ` independent of `μ`, `y`, and `Λ`.
2. **`thm_1_1_density_gap_point_picking_and_barriers`** (`Proofs/PseudolocBarriers.lean`; Section 3 Theorem 1.1):
   - Density-gap multiplicity-one rigidity on any shrinker-density spectrum excluding `(1, 1 + ε_White)`.
   - Intrinsic point-picking parabolic-ball curvature bound `K(Y) ≤ 4 λ_i`, `λ_i ρ_i ≥ M / 2`, `λ_i ≥ 2 M`.
   - Curved speed-5 strict shrinking-sphere barrier speed inequality `(2 + C η)/ρ + C η ≤ 2.2/ρ < 2.4/ρ ≤ (1 − C η)(5/(2ρ))`.
   - Macro-cone confinement `|z₃ − f₀(w)| ≤ √(5(1 + ε²) t)`, tangent-ball refinement `|z₃ − f₀(w)| ≤ (2 K ε + 5/K) √t` for `4 ≤ K ≤ 1/(4√t)`, and `o(√t)` height bound `|z₃| < υ δ` via `K = min(ε^{-1/2}, (4δ)^{-1})`.
3. **`prop_4_1_diverging_slab_margins_and_junctions`** (`Proofs/SlabComparison.lean`; Section 4 Proposition 4.1, Section 5):
   - Diverging per-slab spatial margin `Δ_R = μ R / (2 J) → ∞`, strict retained radius `R_J > (1 − 3μ/4) R > (1 − μ) R` for `R > 4 J A₀ / μ`, and overlapping positive-time slab-junction lag `t_lag = max(0, t − h/2)` obeying `min(t_*, h/2) ≤ t − t_lag ≤ h/2`.
   - Rescaled step propagation factor `(1 − 2ζ) e^{Δ/2} R_j > Q R_j ≥ R_{j+1}` and height rescaling `e^{Δ/2} (ε_weak / (4 e)) ≤ ε_weak / 4`.
4. **`sec_5_chebyshev_regular_slice_and_prefix_summability`** (`Proofs/ChebyshevPrefix.lean`, `Proofs/Slices.lean`, `Proofs/PrefixEstimates.lean`, `Proofs/RadiusEstimates.lean`, `Proofs/DelayedLyapunov.lean`; Section 5):
   - Genuine Mathlib `MeasureTheory` Chebyshev selection on full-measure regular slices `T_reg`: selects `τ_j ∈ [j + 0.2, j + 0.4] ∩ T_reg` with `d(τ_j) ≤ √5 a_j` (and `d(τ_j) = 0` when `a_j = 0`), plus consecutive slice spacing `0.8 ≤ τ_{j+1} − τ_j ≤ 1.2`.
   - Exact closed-form characterization of `delayedRadius Q R_in a j`.
   - Unconditional Pure-Mathlib proof of finite-prefix summability `∑_{j=0}^n a_j ≤ 2(C₆ E(0)^p + B(R_in))` (proving the discrete summation of `[OAI26, Lemma 9.4]` from scratch) and global summability `Summable (stepAmplitude E)` for any `E(0) < 1` with `E(j) → 0`.
   - Finite-stopping-time bootstrap interval arithmetic `L > 2 ⇒ ∃ i, i + 1 < L ≤ i + 2 ∧ L − τ_i ≤ 1.8 < 2`.
5. **`thm_1_3_delayed_radius_and_polynomial_rates`** (`Proofs/DelayedRates.lean`, `Proofs/DelayedLyapunov.lean`, `Proofs/RadiusEstimates.lean`, `Proofs/Slices.lean`; Section 6.1–6.2 Theorem 1.3(1)–(2)):
   - Exact exponent calibration: for every `p ∈ (0, θ)`, constructs `0 < η < c < θ` with `(θ − c)/(1 − c) = p`.
   - Polynomial energy decay `E(n) ≤ C_E n^{-1/(1-2p)}` without `log log` loss, tail summability `∑' j, a_{m+j} ≤ K m^{-p/(1-2p)}`, and growing-aperture logarithmic radius `R_j ≥ 2 c₀ √(log(j + 2))`.
   - Integral dissipation decay `∫_m^∞ d(s) ds ≤ K m^{-γ}` via Cauchy–Schwarz on unit slabs, Gagliardo–Nirenberg `C^k` exponent upgrade `τ^{-γ + ε}`, and backward parabolic-cone rescaled coordinate equivalence with growing-aperture dominance.
6. **`thm_1_3_empty_collar_and_brakke_subtraction`** (`Proofs/EmptyCollarBrakke.lean`; Section 6.3 and Section 7.3 Theorem 1.3(3) / Theorem 1.4(3)):
   - Compact self-shrinker radius lower bound `R_max ≥ 2`, `R_S = R_max + 1 ≥ 3`.
   - Fixed empty-collar containment in `ℝ³`: every closed ball of radius `2.4 r₁` centered on the closed collar lies inside the open empty shell, and both Euclidean speed-4 (`5.76 − 4.4 = 1.36 > 0`) and curved speed-5 (`5.76 − 5.5 = 0.26 > 0`) spheres stay strictly nonempty throughout `[t₁, t₂]`.
   - Measure-theoretic Brakke subtraction on `Measure Vec3`: deduces `ν_t(E) = μ_t^Σ(E)` for every measurable subset `E ⊆ B_{ρ₀}(x₀)` and every `t ∈ [t₁, t₀)`, plus complete post-extinction local emptiness `ν_{t'}(B_{ρ₀}(x₀)) = 0` for all `t' ∈ [t₀, t₂]`.
7. **`lem_7_2_gluing_radius_shift_and_curved_forcing`** (`Proofs/CurvedGluing.lean`; Section 7.2 Lemma 7.2):
   - Glued global Euclidean area-ratio constant `Λ_Eucl = 8 Λ + C₀ Λ_S`.
   - Uniform `R_j − 3` cutoff-collar and exponent shifts (`R ≥ 20` and `R ≥ 12/η`).
   - Capped-radius `R_j ≤ √(4 τ_j)` forcing dominance `e^{-τ_j} ≤ e^{-R_j²/4} < e^{-(R_j − 3)²/8}` verifying literal single-slice transfer at `R_j' = R_j − 3`, and subadditivity of `s ↦ s^{1-θ}` for `θ ∈ (0, 1/2)`.
8. **`lem_7_3_curved_capped_radii_and_curved_rates`** (`Proofs/CurvedRates.lean`, `Proofs/DelayedLyapunov.lean`, `Proofs/PrefixEstimates.lean`, `Proofs/RadiusEstimates.lean`; Section 7.3 Lemma 7.3 and Theorem 1.4(3)):
   - Exact capped delayed-radius decomposition `cappedDelayedRadius = min(delayedRadius, √(4(τ_shift + j)))` for `τ_shift ≥ 1/(Q² − 1)`.
   - Uniform curved metric and chart-change forcing decay `√(4(τ_shift + j + 1)) e^{-(τ_shift + j)} ≤ C_f e^{-τ_shift/2}`.
   - Unconditional curved finite-prefix length bound with explicit `e^{-σ τ_shift} / (1 − e^{-σ})` forcing term, global summability, and curved polynomial energy/tail decay with growing-aperture radius `R_j ≥ 2 c₀ √(log(j + 2))`.

## 2. Constructive Non-Vacuity Witnesses (2 Declarations)

- `nv_individual_mcf_interfaces` and `nv_joint_mcf_interface` (`Proofs/ConsistencyWitnesses.lean`) constructively inhabit all 8 typed interface structures in `Defs/Core.lean` individually and simultaneously on a single coherent regular model (with nontrivial post-extinction interval `t₀ < t₂`), demonstrating mutual consistency (non-vacuity) of every hypothesis.

## 3. Conditional Main-Theorem & Section-Pipeline Assemblies (6 Declarations, `PROVED GIVEN`)

All 6 top-level assemblies (`Proofs/MainAssemblies.lean`, re-exported by `Paper/Statements.lean`) use zero custom axioms; cited results and geometric-analysis/PDE inputs enter solely as explicit fields of typed structures in `Defs/Core.lean`:

- **`thm_1_1_curved_weak_pseudolocality`** (`PROVED GIVEN WhiteEpsRegInput, EH91InteriorInput, CurvedPseudolocAndComparisonBridge`): combines White's shrinker density gap (`[Whi05]`, Propositions 2.10 and 3.2(1)), Ecker–Huisken / Schauder interior derivative bounds (`[EH91]`), and Lean's proved density-gap rigidity and `o(√t)` barrier height refinement.
- **`prop_4_1_weak_uniform_comparison`** (`PROVED GIVEN WhiteEpsRegInput, EH91InteriorInput, CurvedPseudolocAndComparisonBridge`): combines Lean's proved diverging slab-margin and overlapping junction-lag engine with `EH91InteriorInput` to deduce `t`-uniform derivative bounds on `[t_*, U]`, density-gap rigidity, and the epsilon-delta vanishing error modulus.
- **`thm_1_2_all_times_uniqueness_R3`** (`PROVED GIVEN BK24AlmostRegularInput, OAI26StaticInput, EuclideanUniquenessBridge`): combines Bamler–Kleiner's almost-regular flow structure (`[BK24]`), `[OAI26]` static single-slice Łojasiewicz–Simon input and all-endpoint Brakke upgrade, Lean's proved Chebyshev regular-slice selection, unconditional delayed-radius summability, and complete-metric-space Cauchy completeness to prove full-family convergence `M(j) → S`, uniqueness `S' = S` of every subsequential tangent limit, and pairwise all-endpoint Brakke uniqueness.
- **`thm_1_3_rates_isolation_and_axes`** (`PROVED GIVEN BK24AlmostRegularInput, OAI26StaticInput, EuclideanUniquenessBridge, CompactShrinkerIsolationBridge`): deduces backward parabolic-cone rescaled embedding and growing-aperture dominance, explicit polynomial convergence rates for energy, tail length, slice distance `dist (M m) S`, and `C^k` norms, two-sided compact-shrinker isolation and local extinction via measure-theoretic Brakke subtraction, and uniqueness of every intrinsic asymptotic invariant (conical links and cylindrical axes).
- **`thm_1_4_curved_three_manifold_uniqueness`** (`PROVED GIVEN OAI26StaticInput, CurvedThreeManifoldBridge, CompactShrinkerIsolationBridge`): deduces full-family convergence `M(j) → S`, subsequential limit uniqueness `S' = S`, polynomial energy/tail/distance decay, growing-aperture radius, two-sided compact-shrinker local extinction, intrinsic invariant uniqueness, and pairwise all-endpoint Brakke uniqueness in curved Riemannian three-manifolds.
- **`sec_2_to_7_end_to_end_mcf_uniqueness_pipeline`**: integrates all 8 typed interfaces and the proved engines across Theorems 1.1–1.4 and Proposition 4.1 in one theorem.

## 4. Route Differences Relative to the Printed Proofs

- **Unified Lyapunov proof for delayed-radius rates (`Proofs/DelayedLyapunov.lean`, Targets 5 and 8):** In Sections 6.2 and 7.3, the printed paper proves polynomial energy and tail decay via ancestor-multiplicity charging (`N(i) ≤ C₅ log log(1/A) + C₆`) and a two-step dyadic induction. In Lean, `Proofs/DelayedLyapunov.lean` proves the exact same printed conclusions (`E(n) ≤ C_E n^{-1/(1-2p)}`, `∑' j, a_{m+j} ≤ K m^{-p/(1-2p)}`, `R_j ≥ 2 c₀ √(log(j + 2))`) uniformly for both flat and curved capped schedules via an augmented Lyapunov energy `F(j) = E(j+1) + z(j)²` with `z(j) = exp(−R(j)²/8)`. The delayed recursion gives `z(j+1) ≤ max(a(j+1), ρ z(j))` with `ρ < 1`, hence `F(j) − F(j+1) ≥ (1 − ρ²) z(j)²` and `F(j)^{1-p} ≤ K z(j)`; concavity at `p` yields summability and tail decay, while concavity at `1 − 2p` yields linear growth of `F(j)^{-(1-2p)}` and therefore both polynomial rates and the growing-aperture logarithmic radius.
- **Direct logarithmic layer-cake integration (`Proofs/GaussianTails.lean`, Target 1):** The Gaussian tail bounds are proved directly by Mathlib's layer-cake formula (`lintegral_eq_lintegral_meas_lt`) against the exact logarithmic superlevel-area majorant `Λ D (−log t)`, and the interior curvature bound uses the pointwise wider-Gaussian inequality `(r²/t) e^{-r²/(4t)} ≤ 4 e^{-r²/(8t)}`.

## 5. Explicit Scope Boundary

Intrinsic rectifiable varifold first-variation calculus, geodesic normal-coordinate Hessian comparison in smooth Riemannian three-manifolds, parabolic Schauder interior estimates, White's `K_{2,α}^g` compactness and `ε`-regularity (`[Whi05]`), Ecker–Huisken graphical curvature estimates (`[EH91]`), mod-2 degree homotopy non-disappearance, Bamler–Kleiner multiplicity-one and almost-regular flow theory (`[BK24]`), Wang's shrinker end classification (`[Wan16]`), the static single-slice Łojasiewicz–Simon inequality and improved graph theorem (`[OAI26]`, Proposition 8.1 and Lemma 9.1), and smooth tail gluing remain in the paper and enter the 6 conditional assemblies solely through the explicit typed interfaces in `Defs/Core.lean`.

## 6. Verification Record

Verification covers a clean offline build from empty (`lake build MCFAllTimesUniqueness`), `#print axioms` on all 16 declarations (`PrintAxioms.lean`), native `leanchecker` replay, concurrent external kernel replay (`lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, standalone `nanoda 0.4.32`, Lean default and paranoid), and sandboxed `lake comparator` in standard, `--paranoid`, and standalone `nanoda 0.4.32` modes against `comparator/Challenge.lean`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
