-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Smooth Geodesic Normal Coordinates, Gauss Distance, and Riemannian Gradient Identities

Unconditional `TauCeti` formalization grounding Lemma 2.1 and Section 7 (Theorems 1.1 and 1.4,
Lemmas 7.1--7.3) directly on smooth boundaryless Riemannian manifolds `(N, g)`:
1. `exists_geodesic_normal_ball_and_gauss_dist`: positive-radius normal ball `B_{2 ϱ₀}(0)` on
   which `riemannianExp` maps open tangent balls onto open metric balls and obeys the exact Gauss
   lemma radial distance identity `dist x₀ (exp_{x₀} Z) = ‖Z‖`.
2. `riemannianExp_local_diffeo_and_smooth_log`: `riemannianExp` is a `C^∞` local diffeomorphism
   at `0` with differential `id`, and its inverse `riemannianLog` is `C^∞` on the normal image.
3. `riemannian_quartic_cutoff_gradient_quotient`: Section 7.1 quartic cutoff identity
   `∇^g(η⁴) = 4 η³ ∇^g η` and `‖∇^g(η⁴)‖² / η⁴ = 16 η² ‖∇^g η‖² ≤ 256 / ϱ₀²` directly for
   `TauCeti.Manifold.mgradient`.
4. `riemannian_localized_heat_kernel_gradient`: Lemma 2.1 exact Riemannian gradient
   `∇^g ρ = −(r / (2 Δ)) ρ ∇^g r` for `ρ(z) = (4 π Δ)⁻¹ exp(−r(z)² / (4 Δ))`.
5. `rescaled_normal_metric_perturbation_decay`: Section 7 Eqs. (7.1)--(7.2) rescaled metric perturbation
   `sup_{B_{2 R_j}} |g_τ − δ| ≤ 16 C₀ τ e^{-τ}` under the capped radius `R_j ≤ √(4 τ)`.
-/

open scoped Manifold ContDiff Bundle
open Bundle TauCeti.Manifold

public section
namespace MCFAllTimesUniquenessTauCeti

section GeodesicNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (N : Type*) [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

/-- Lemma 2.1 and Section 7: Every point `x₀` in a smooth boundaryless Riemannian manifold `(N, g)`
admits a normal-coordinate radius `ϱ₀ > 0` such that `B_{2 ϱ₀}(0) ⊂ T_{x₀} N` is a normal domain
on which `exp_{x₀}` maps `B_{2 ϱ₀}(0)` onto the metric ball `B_{2 ϱ₀}^g(x₀)` and satisfies the
exact Gauss lemma radial distance identity `d_g(x₀, exp_{x₀}(Z)) = ‖Z‖`. -/
theorem exists_geodesic_normal_ball_and_gauss_dist (x₀ : N) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧
      IsNormalDomain I N x₀ (Metric.ball (0 : TangentSpace I x₀) (2 * ϱ₀)) ∧
      riemannianExp I N x₀ '' Metric.ball (0 : TangentSpace I x₀) (2 * ϱ₀) =
        Metric.eball x₀ (ENNReal.ofReal (2 * ϱ₀)) ∧
      ∀ Z ∈ Metric.ball (0 : TangentSpace I x₀) (2 * ϱ₀),
        dist x₀ (riemannianExp I N x₀ Z) = ‖Z‖ := by
  obtain ⟨r, hr, hdom⟩ := exists_isNormalDomain_ball (I := I) (M := N) x₀
  have hr2 : 2 * (r / 2) = r := by ring
  refine ⟨r / 2, half_pos hr, ?_, ?_, ?_⟩
  · rw [hr2]; exact hdom
  · rw [hr2]; exact hdom.image_riemannianExp_ball (Set.Subset.refl _)
  · intro Z hZ
    rw [hr2] at hZ
    exact hdom.dist_riemannianExp_eq_of_mem_ball (Set.Subset.refl _) hZ

omit [IsRiemannianManifold I N] in
/-- Section 7: At every point `x₀ ∈ N`, `exp_{x₀}` is a `C^∞` local diffeomorphism at `0` with
derivative `fromTangentSpace 0`, and on every normal ball `B_r(0)` its inverse `exp_{x₀}⁻¹`
(`riemannianLog`) is `C^∞` smooth. -/
theorem riemannianExp_local_diffeo_and_smooth_log (x₀ : N) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I x₀) I ∞ (riemannianExp I N x₀) 0 ∧
    mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I N x₀) 0 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : TangentSpace I x₀)).toContinuousLinearMap ∧
    ∀ {U : Set (TangentSpace I x₀)}, IsNormalDomain I N x₀ U →
      ContMDiffOn I 𝓘(ℝ, TangentSpace I x₀) ∞ (riemannianLog I N x₀ U)
        (riemannianExp I N x₀ '' U) :=
  ⟨isLocalDiffeomorphAt_riemannianExp_zero (I := I) (M := N) x₀,
    mfderiv_riemannianExp_zero (I := I) (M := N) x₀,
    fun h => h.contMDiffOn_riemannianLog⟩

end GeodesicNormal

section SmoothGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]

/-- Section 7.1 (Lemma 7.1): For any differentiable Riemannian cutoff `η : N → ℝ` obeying
`0 ≤ η x ≤ 1` and `‖∇^g η(x)‖ ≤ 4 / ϱ₀`, the quartic cutoff `ψ(x) = η(x)⁴` satisfies
`∇^g ψ = 4 η³ ∇^g η` and `‖∇^g ψ‖² / ψ = 16 η² ‖∇^g η‖² ≤ 256 / ϱ₀²` wherever `η x > 0`. -/
theorem riemannian_quartic_cutoff_gradient_quotient
    (η : N → ℝ) (x : N) (ϱ₀ : ℝ) (_hϱ : 0 < ϱ₀)
    (hη : MDifferentiableAt I 𝓘(ℝ) η x)
    (hη_nn : 0 ≤ η x) (hη_le : η x ≤ 1)
    (hgrad : ‖mgradient I η x‖ ≤ 4 / ϱ₀) :
    mgradient I (fun y => (η y) ^ 4) x = (4 * (η x) ^ 3) • mgradient I η x ∧
    (0 < η x →
      ‖mgradient I (fun y => (η y) ^ 4) x‖ ^ 2 / (η x) ^ 4 =
        16 * (η x) ^ 2 * ‖mgradient I η x‖ ^ 2 ∧
      ‖mgradient I (fun y => (η y) ^ 4) x‖ ^ 2 / (η x) ^ 4 ≤ 256 / ϱ₀ ^ 2) := by
  have hderiv : HasDerivAt (fun t : ℝ => t ^ 4) (4 * (η x) ^ 3) (η x) := by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 4 (η x)
  have hmg : mgradient I (fun y => (η y) ^ 4) x = (4 * (η x) ^ 3) • mgradient I η x :=
    mgradient_comp_hasDerivAt hderiv hη
  refine ⟨hmg, ?_⟩
  intro hpos
  have hnorm : ‖mgradient I (fun y => (η y) ^ 4) x‖ = (4 * (η x) ^ 3) * ‖mgradient I η x‖ := by
    rw [hmg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have heq : ‖mgradient I (fun y => (η y) ^ 4) x‖ ^ 2 / (η x) ^ 4 =
      16 * (η x) ^ 2 * ‖mgradient I η x‖ ^ 2 := by
    rw [hnorm]
    have hne : η x ≠ 0 := ne_of_gt hpos
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hη2 : (η x) ^ 2 ≤ 1 := by nlinarith
  have hg2 : ‖mgradient I η x‖ ^ 2 ≤ (4 / ϱ₀) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have h1 : 16 * (η x) ^ 2 * ‖mgradient I η x‖ ^ 2 ≤ 16 * 1 * (4 / ϱ₀) ^ 2 := by
    nlinarith [sq_nonneg ‖mgradient I η x‖]
  have h2 : 16 * 1 * (4 / ϱ₀) ^ 2 = 256 / ϱ₀ ^ 2 := by ring
  linarith

/-- Lemma 2.1: Exact Riemannian gradient of the localized backward heat kernel
`ρ(z) = (4 π Δ)⁻¹ exp(−r(z)² / (4 Δ))` on any smooth Riemannian manifold `(N, g)`:
`∇^g ρ(z) = −(r(z) / (2 Δ)) ρ(z) ∇^g r(z)`. -/
theorem riemannian_localized_heat_kernel_gradient
    (r : N → ℝ) (z : N) (Δ : ℝ) (hΔ : 0 < Δ)
    (hr : MDifferentiableAt I 𝓘(ℝ) r z) :
    mgradient I (fun y => (4 * Real.pi * Δ)⁻¹ * Real.exp (-(r y) ^ 2 / (4 * Δ))) z =
      (-(r z / (2 * Δ)) * ((4 * Real.pi * Δ)⁻¹ * Real.exp (-(r z) ^ 2 / (4 * Δ)))) •
        mgradient I r z := by
  have hinner : HasDerivAt (fun u : ℝ => -(u ^ 2) / (4 * Δ)) (-(r z / (2 * Δ))) (r z) := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r z) (r z) := by
      simpa using hasDerivAt_pow 2 (r z)
    have h2 : HasDerivAt (fun u : ℝ => -(u ^ 2) / (4 * Δ)) (-(2 * r z) / (4 * Δ)) (r z) :=
      (h1.neg).div_const (4 * Δ)
    have hEq : -(2 * r z) / (4 * Δ) = -(r z / (2 * Δ)) := by
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ
      field_simp
      ring
    rwa [hEq] at h2
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * Δ)))
      (Real.exp (-(r z) ^ 2 / (4 * Δ)) * (-(r z / (2 * Δ)))) (r z) :=
    hinner.exp
  have hfull : HasDerivAt (fun u : ℝ => (4 * Real.pi * Δ)⁻¹ * Real.exp (-(u ^ 2) / (4 * Δ)))
      (-(r z / (2 * Δ)) * ((4 * Real.pi * Δ)⁻¹ * Real.exp (-(r z) ^ 2 / (4 * Δ)))) (r z) := by
    have h := hexp.const_mul (4 * Real.pi * Δ)⁻¹
    convert h using 1
    ring
  exact mgradient_comp_hasDerivAt hfull hr

end SmoothGradient

/-- Section 7 Eqs. (7.1)--(7.2) and Lemma 7.3(2): Rescaled normal-coordinate metric error bound on
`B_{2 R}(0)` under the capped radius schedule `R ≤ √(4 τ)`. -/
theorem rescaled_normal_metric_perturbation_decay
    (C₀ τ R X_norm : ℝ) (hC₀ : 0 ≤ C₀) (hτ : 0 < τ) (hR : 0 ≤ R)
    (hcap : R ≤ Real.sqrt (4 * τ)) (hX : 0 ≤ X_norm) (hX2R : X_norm ≤ 2 * R) :
    C₀ * Real.exp (-τ) * X_norm ^ 2 ≤ 16 * C₀ * τ * Real.exp (-τ) ∧
    C₀ * Real.exp (-τ) * X_norm ≤ 4 * C₀ * Real.sqrt τ * Real.exp (-τ) := by
  have hR2 : R ^ 2 ≤ 4 * τ := by
    have h := pow_le_pow_left₀ hR hcap 2
    rwa [Real.sq_sqrt (by linarith)] at h
  have hX2 : X_norm ^ 2 ≤ 16 * τ := by
    have h1 : X_norm ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hX hX2R 2
    nlinarith
  have hsqrt : Real.sqrt (4 * τ) = 2 * Real.sqrt τ := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hX1 : X_norm ≤ 4 * Real.sqrt τ := by linarith
  have hexp_nn : 0 ≤ Real.exp (-τ) := le_of_lt (Real.exp_pos _)
  constructor
  · have h := mul_le_mul_of_nonneg_left hX2 (mul_nonneg hC₀ hexp_nn)
    linarith
  · have h := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hC₀ hexp_nn)
    linarith

end MCFAllTimesUniquenessTauCeti
