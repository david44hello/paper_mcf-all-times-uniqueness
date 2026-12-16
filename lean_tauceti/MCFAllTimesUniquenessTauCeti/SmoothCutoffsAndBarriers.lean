-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Smooth Radial Cutoffs (`ContDiff ℝ ∞`), Shrinking-Sphere Barrier ODEs, and Heat-Kernel Derivatives

Pure-Mathlib constructive realizations discharging smooth-cutoff existence (Lemma 2.1, Section 6.3,
Section 7.2), exact Euclidean and curved speed-5 shrinking-sphere ODEs (Sections 3, 6.3, 7.3),
and the backward heat-kernel time derivative (Lemma 2.1, Lemma 7.1):
1. `exists_smooth_radial_cutoff_vec3`: genuine `ContDiff ℝ ∞` compactly supported radial cutoff on
   `ℝ³` equal to `1` on `cl(B_{r_in}(x₀))`, `0` outside `B_{r_out}(x₀)`, with `fderiv ℝ χ x = 0`
   outside the open annulus `{r_in < ‖x − x₀‖ < r_out}`.
2. `exists_empty_collar_smooth_cutoff`: Section 6.3 time-independent smooth cutoff `φ` equal to `1`
   on `cl(B_{(2 R_S − 0.4) r₁}(x₀))`, `0` outside `B_{(2 R_S + 0.4) r₁}(x₀)`, with `fderiv ℝ φ = 0`
   everywhere outside the fixed open spherical collar `{(2 R_S − 0.5) r₁ < ‖x − x₀‖ < (2 R_S + 0.5) r₁}`.
3. `exists_tail_gluing_smooth_cutoff`: Lemma 7.2 smooth cutoff `ζ_j` equal to `1` on
   `cl(B_{R_j − 3/2}(0))` and `0` outside `B_{R_j − 1/2}(0)`.
4. `euclidean_shrinking_sphere_ode`: exact MCF radius ODE `r'(t) = −2 / r(t)` for `r(t) = √(ρ² − 4t)`.
5. `curved_speed5_barrier_ode`: strict speed-5 curved barrier ODE `r₅'(t) = −5 / (2 r₅(t))`.
6. `backward_heat_kernel_time_deriv`: exact `∂_s ρ = ((t − s)⁻¹ − r² / (4(t − s)²)) ρ` for `s < t`.
-/

open scoped ContDiff

public section
namespace MCFAllTimesUniquenessTauCeti

/-- Ambient Euclidean three-space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Constructive existence of a `ContDiff ℝ ∞` compactly supported radial cutoff on `ℝ³`
equal to `1` on `Metric.closedBall x₀ r_in`, `0` outside `Metric.ball x₀ r_out`, bounded in
`[0, 1]`, with vanishing Fréchet derivative outside the open annulus `r_in < ‖x − x₀‖ < r_out`. -/
theorem exists_smooth_radial_cutoff_vec3
    (x₀ : Vec3) (r_in r_out : ℝ) (hr_in : 0 < r_in) (hr_lt : r_in < r_out) :
    ∃ χ : Vec3 → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      (∀ x : Vec3, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : Vec3, ‖x - x₀‖ ≤ r_in → χ x = 1) ∧
      (∀ x : Vec3, r_out ≤ ‖x - x₀‖ → χ x = 0) ∧
      (∀ x : Vec3, ‖x - x₀‖ < r_in ∨ r_out < ‖x - x₀‖ → fderiv ℝ χ x = 0) := by
  let b : ContDiffBump x₀ := ⟨r_in, r_out, hr_in, hr_lt⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x => ⟨b.nonneg, b.le_one⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
  · intro x hx
    exact b.zero_of_le_dist (by simpa [dist_eq_norm] using hx)
  · intro x hx
    rcases hx with hlt | hgt
    · have hEq : b =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (show x ∈ Metric.ball x₀ r_in by simpa [Metric.mem_ball, dist_eq_norm] using hlt)]
          with y hy
        exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      rw [hEq.fderiv_eq]
      simp
    · have hEq : b =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : Vec3 | r_out < ‖y - x₀‖} :=
          isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact b.zero_of_le_dist (by simpa [dist_eq_norm] using le_of_lt hy)
      rw [hEq.fderiv_eq]
      simp

/-- Section 6.3 (Theorem 1.3(3) and Theorem 1.4(3)): Constructive `ContDiff ℝ ∞` time-independent
cutoff `φ` for compact-shrinker Brakke subtraction, equal to `1` on `cl(B_{(2 R_S − 0.4) r₁}(x₀))`,
vanishing outside `B_{(2 R_S + 0.4) r₁}(x₀)`, with `fderiv ℝ φ x = 0` everywhere outside the fixed
open spherical collar `{(2 R_S − 0.5) r₁ < ‖x − x₀‖ < (2 R_S + 0.5) r₁}`. -/
theorem exists_empty_collar_smooth_cutoff
    (x₀ : Vec3) (R_S r₁ : ℝ) (hRS : 3 ≤ R_S) (hr₁ : 0 < r₁) :
    ∃ φ : Vec3 → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      (∀ x : Vec3, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x : Vec3, ‖x - x₀‖ ≤ (2 * R_S - 2 / 5) * r₁ → φ x = 1) ∧
      (∀ x : Vec3, (2 * R_S + 2 / 5) * r₁ ≤ ‖x - x₀‖ → φ x = 0) ∧
      (∀ x : Vec3,
        ¬((2 * R_S - 1 / 2) * r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < (2 * R_S + 1 / 2) * r₁) →
        fderiv ℝ φ x = 0) := by
  have hrin : 0 < (2 * R_S - 2 / 5) * r₁ := by nlinarith
  have hlt : (2 * R_S - 2 / 5) * r₁ < (2 * R_S + 2 / 5) * r₁ := by nlinarith
  obtain ⟨φ, hsm, hcs, hbnd, hone, hzero, hfd⟩ :=
    exists_smooth_radial_cutoff_vec3 x₀ _ _ hrin hlt
  refine ⟨φ, hsm, hcs, hbnd, hone, hzero, ?_⟩
  intro x hnot
  apply hfd x
  by_cases hle : ‖x - x₀‖ ≤ (2 * R_S - 1 / 2) * r₁
  · left; nlinarith
  · right
    push Not at hle
    have hge : (2 * R_S + 1 / 2) * r₁ ≤ ‖x - x₀‖ := by
      by_contra hlt2
      push Not at hlt2
      exact hnot ⟨hle, hlt2⟩
    nlinarith

/-- Lemma 7.2: Constructive `ContDiff ℝ ∞` tail-gluing radial cutoff `ζ_j` equal to `1` on
`cl(B_{R_j − 3/2}(0))` and `0` outside `B_{R_j − 1/2}(0)` for every `R_j ≥ 20`. -/
theorem exists_tail_gluing_smooth_cutoff (R_j : ℝ) (hR : 20 ≤ R_j) :
    ∃ ζ : Vec3 → ℝ,
      ContDiff ℝ ∞ ζ ∧
      HasCompactSupport ζ ∧
      (∀ x : Vec3, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x : Vec3, ‖x‖ ≤ R_j - 3 / 2 → ζ x = 1) ∧
      (∀ x : Vec3, R_j - 1 / 2 ≤ ‖x‖ → ζ x = 0) := by
  obtain ⟨ζ, hsm, hcs, hbnd, hone, hzero, _⟩ :=
    exists_smooth_radial_cutoff_vec3 (0 : Vec3) (R_j - 3 / 2) (R_j - 1 / 2)
      (by linarith) (by linarith)
  refine ⟨ζ, hsm, hcs, hbnd, ?_, ?_⟩
  · intro x hx; exact hone x (by simpa using hx)
  · intro x hx; exact hzero x (by simpa using hx)

/-- Section 3 and Section 6.3: Exact Euclidean shrinking-sphere mean curvature flow ODE:
`r(t) = √(ρ² − 4 t)` satisfies `r'(t) = −2 / r(t)` for every `t < ρ² / 4`. -/
theorem euclidean_shrinking_sphere_ode (ρ t : ℝ) (ht : 4 * t < ρ ^ 2) :
    HasDerivAt (fun s : ℝ => Real.sqrt (ρ ^ 2 - 4 * s))
      (-(2 / Real.sqrt (ρ ^ 2 - 4 * t))) t := by
  have hpos : 0 < ρ ^ 2 - 4 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ => ρ ^ 2 - 4 * s) (-4) t := by
    have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    convert (hasDerivAt_const t (ρ ^ 2)).sub h1 using 1
    ring
  have hsq := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hlin
  convert hsq using 1
  · ext s; rfl
  · have hsne : Real.sqrt (ρ ^ 2 - 4 * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp
    ring

/-- Section 3 and Section 7.3: Exact curved speed-5 strict shrinking-sphere barrier ODE:
`r₅(t) = √(ρ² − 5 t)` satisfies `r₅'(t) = −5 / (2 r₅(t))` for every `t < ρ² / 5`. -/
theorem curved_speed5_barrier_ode (ρ t : ℝ) (ht : 5 * t < ρ ^ 2) :
    HasDerivAt (fun s : ℝ => Real.sqrt (ρ ^ 2 - 5 * s))
      (-(5 / (2 * Real.sqrt (ρ ^ 2 - 5 * t)))) t := by
  have hpos : 0 < ρ ^ 2 - 5 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ => ρ ^ 2 - 5 * s) (-5) t := by
    have h1 : HasDerivAt (fun s : ℝ => 5 * s) 5 t := by
      simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
    convert (hasDerivAt_const t (ρ ^ 2)).sub h1 using 1
    ring
  have hsq := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hlin
  convert hsq using 1
  · ext s; rfl
  · have hsne : Real.sqrt (ρ ^ 2 - 5 * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp

/-- Lemma 2.1 and Lemma 7.1: Exact time derivative of the 2-dimensional backward heat kernel
`ρ(r, s) = (4 π (t − s))⁻¹ exp(−r² / (4 (t − s)))` for `s < t`:
`∂_s ρ(r, s) = ((t − s)⁻¹ − r² / (4 (t − s)²)) ρ(r, s)`. -/
theorem backward_heat_kernel_time_deriv (r t s : ℝ) (hst : s < t) :
    HasDerivAt (fun u : ℝ => (4 * Real.pi * (t - u))⁻¹ * Real.exp (-(r ^ 2) / (4 * (t - u))))
      (((t - s)⁻¹ - r ^ 2 / (4 * (t - s) ^ 2)) *
        ((4 * Real.pi * (t - s))⁻¹ * Real.exp (-(r ^ 2) / (4 * (t - s))))) s := by
  have hts : 0 < t - s := by linarith
  have hts_ne : t - s ≠ 0 := ne_of_gt hts
  have hpi_ne : (4 * Real.pi * (t - s)) ≠ 0 := by positivity
  have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
    have h := (hasDerivAt_const s t).sub (hasDerivAt_id s)
    convert h using 1
    · ext u; rfl
    · ring
  have hpref : HasDerivAt (fun u : ℝ => (4 * Real.pi * (t - u))⁻¹)
      ((4 * Real.pi) / (4 * Real.pi * (t - s)) ^ 2) s := by
    have hmul : HasDerivAt (fun u : ℝ => 4 * Real.pi * (t - u)) (-(4 * Real.pi)) s := by
      simpa using hsub.const_mul (4 * Real.pi)
    have hinv := hmul.inv hpi_ne
    convert hinv using 1
    ring
  have harg : HasDerivAt (fun u : ℝ => -(r ^ 2) / (4 * (t - u)))
      (-(r ^ 2) / (4 * (t - s) ^ 2)) s := by
    have hden : HasDerivAt (fun u : ℝ => 4 * (t - u)) (-4) s := by
      simpa using hsub.const_mul (4 : ℝ)
    have hinv : HasDerivAt (fun u : ℝ => (4 * (t - u))⁻¹) (4 / (4 * (t - s)) ^ 2) s := by
      have h := hden.inv (by positivity : 4 * (t - s) ≠ 0)
      convert h using 1; ring
    have hcm := hinv.const_mul (-(r ^ 2))
    convert hcm using 1
    · ext u; ring
    · field_simp
  have hexp := harg.exp
  have hprod := hpref.mul hexp
  convert hprod using 1
  field_simp
  ring

end MCFAllTimesUniquenessTauCeti
