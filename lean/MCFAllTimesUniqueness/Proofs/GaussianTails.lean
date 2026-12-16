-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace MCFAllTimesUniqueness.Gaussian

/-- Integral of the logarithmic superlevel-area majorant. -/
lemma log_bound {u L : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hL : 0 ≤ L) :
    (∫⁻ t in Ioc 0 u, ENNReal.ofReal (L * -Real.log t)) =
      ENNReal.ofReal (L * (u - u * Real.log u)) := by
  have hi : IntegrableOn Real.log (Ioc 0 u) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp intervalIntegral.intervalIntegrable_log'
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] fun t => L * -Real.log t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hL (neg_nonneg.mpr (Real.log_nonpos ht.1.le (ht.2.trans hu1)))
  have hint : Integrable (fun t => L * -Real.log t) (volume.restrict (Ioc 0 u)) :=
    hi.neg.const_mul L
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn,
    integral_const_mul, integral_neg, ← intervalIntegral.integral_of_le hu.le, integral_log]
  congr 1; ring

/-- Layer cake with a spatial cutoff. Every nonempty level is contained in
a closed ball of squared radius -D log t. No density of the measure is assumed. -/
theorem tail {μ : Measure Vec3} {y : Vec3} {Λ R D : ℝ}
    (hΛ : 0 ≤ Λ) (harea : HasQuadAreaBoundAt μ y Λ) (hR : 0 ≤ R) (hD : 0 < D) :
    (∫⁻ x in {x : Vec3 | R ≤ ‖x - y‖}, ENNReal.ofReal (Real.exp (-‖x-y‖^2 / D)) ∂μ) ≤
      ENNReal.ofReal (Λ * (D + R^2) * Real.exp (-R^2 / D)) := by
  let u := Real.exp (-R^2 / D)
  let A := {x : Vec3 | R ≤ ‖x-y‖}
  let f (x : Vec3) := Real.exp (-‖x-y‖^2 / D)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) hD.le)
  have hf : Measurable f := by unfold f; fun_prop
  have hlevel (t : ℝ) (ht : 0 < t) :
      (μ.restrict A) {x | t < f x} ≤
        (Ioc 0 u).indicator (fun s => ENNReal.ofReal (Λ * D * -Real.log s)) t := by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hf)]
    by_cases ht' : t < u
    · rw [indicator_of_mem (show t ∈ Ioc 0 u from ⟨ht, ht'.le⟩)]
      have hpos : 0 < D * -Real.log t := mul_pos hD (neg_pos.mpr (Real.log_neg ht (ht'.trans_le hu1)))
      apply le_trans _ (show μ (Metric.closedBall y √(D * -Real.log t)) ≤ _ from by
        apply (harea _ (Real.sqrt_pos.mpr hpos)).trans
        rw [Real.sq_sqrt hpos.le, mul_assoc])
      apply measure_mono
      rintro x ⟨hx, _⟩
      rw [Metric.mem_closedBall, dist_eq_norm, Real.le_sqrt (norm_nonneg _) hpos.le]
      have hh := Real.log_lt_log ht (show t < Real.exp (-‖x-y‖^2 / D) from hx)
      rw [Real.log_exp, lt_div_iff₀ hD] at hh
      linarith
    · have hempty : {x | t < f x} ∩ A = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨hx, hr⟩
        apply ht'
        exact lt_of_lt_of_le hx (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (pow_le_pow_left₀ hR hr 2)) hD.le))
      rw [hempty, measure_empty]
      exact bot_le
  change (∫⁻ x, ENNReal.ofReal (f x) ∂μ.restrict A) ≤ _
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    hf.aemeasurable]
  apply (setLIntegral_mono' measurableSet_Ioi hlevel).trans
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc 0 u ⊆ Ioi 0 from fun _ h => h.1),
    log_bound hu hu1 (mul_nonneg hΛ hD.le)]
  apply ENNReal.ofReal_le_ofReal
  unfold u
  rw [Real.log_exp]
  apply le_of_eq
  field_simp
  ring

lemma weighted_tail {μ : Measure Vec3} {y : Vec3} {Λ R D K : ℝ}
    (hΛ : 0 ≤ Λ) (harea : HasQuadAreaBoundAt μ y Λ) (hR : 0 ≤ R) (hD : 0 < D) (hK : 0 ≤ K) :
    (∫⁻ x in {x : Vec3 | R ≤ ‖x - y‖}, ENNReal.ofReal (K * Real.exp (-‖x-y‖^2 / D)) ∂μ) ≤
      ENNReal.ofReal (K * (Λ * (D + R^2) * Real.exp (-R^2 / D))) := by
  simp only [ENNReal.ofReal_mul hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (tail hΛ harea hR hD) bot_le

lemma gaussian_majorant {μ : Measure Vec3} {y : Vec3} {Λ D K : ℝ} {f : Vec3 → ℝ}
    (hΛ : 0 ≤ Λ) (harea : HasQuadAreaBoundAt μ y Λ) (hD : 0 < D) (hK : 0 ≤ K)
    (hf : ∀ z, f z ≤ K * Real.exp (-‖z-y‖^2 / D)) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal (K * (Λ * D)) := by
  have hb := weighted_tail hΛ harea (R := 0) le_rfl hD hK
  rw [show {x : Vec3 | 0 ≤ ‖x-y‖} = Set.univ from Set.eq_univ_of_forall fun _ => norm_nonneg _,
    Measure.restrict_univ] at hb
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, add_zero, mul_one] at hb
  exact (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hf z))).trans hb

lemma polynomial_exp {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (k : ℕ) :
    t ^ k * Real.exp (-(b*t)) ≤ (k.factorial : ℝ) / b ^ k := by
  have hh := Real.pow_div_factorial_le_exp (b*t) (mul_nonneg hb.le ht) k
  rw [Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at hh
  linarith

lemma curvature_pointwise {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (r ^ 2 / t) * ((4 * Real.pi * t)⁻¹ * Real.exp (-r ^ 2 / (4*t))) ≤
      (Real.pi * t)⁻¹ * Real.exp (-r ^ 2 / (8*t)) := by
  have h : r ^ 2 / (4*t) ≤ Real.exp (r ^ 2 / (8*t)) := by
    have h₁ := Real.add_one_le_exp (r^2/(8*t)/2)
    have h₂ : Real.exp (r^2/(8*t)) = (Real.exp (r^2/(8*t)/2))^2 := by
      rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
    have heq : r^2/(4*t) = 4 * (r^2/(8*t)/2) := by ring
    rw [heq, h₂]
    nlinarith [sq_nonneg (Real.exp (r^2/(8*t)/2) - 2)]
  calc
    _ = (Real.pi * t)⁻¹ * (r ^ 2 / (4*t)) * Real.exp (-r ^ 2 / (4*t)) := by ring
    _ ≤ (Real.pi * t)⁻¹ * Real.exp (r ^ 2 / (8*t)) * Real.exp (-r ^ 2 / (4*t)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end MCFAllTimesUniqueness.Gaussian

namespace MCFAllTimesUniqueness
open Gaussian

theorem lem_2_1_loc_mono_algebra_and_gaussian_tails_proved :
    (∀ (H xPerp gChi : Vec3) (χ ρ Δ : ℝ), 0 ≤ χ → 0 ≤ ρ → 0 < Δ →
      4 * χ * ρ * inner ℝ gChi (H + (1 / (2 * Δ)) • xPerp) ≤
        (1 / 2) * χ ^ 2 * ρ * ‖H + (1 / (2 * Δ)) • xPerp‖ ^ 2 + 8 * ρ * ‖gChi‖ ^ 2) ∧
    (∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧ ∀ s : ℝ, 0 < s →
      s ^ (-(k : ℤ)) * Real.exp (-(9 / 64 : ℝ) / s) ≤ C_k * Real.exp (-(1 / 10 : ℝ) / s)) ∧
    (∀ (μ : MeasureTheory.Measure Vec3) (y : Vec3) (Λ : ℝ),
      0 ≤ Λ → HasQuadAreaBoundAt μ y Λ →
      (∀ t : ℝ, 0 < t →
        ∫⁻ z in {z : Vec3 | (3 / 4 : ℝ) ≤ ‖z - y‖},
          ENNReal.ofReal ((4 * Real.pi * t)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (4 * t))) ∂μ ≤
            ENNReal.ofReal ((Λ / Real.pi) * (1 + 9 / (64 * t)) * Real.exp (-9 / (64 * t)))) ∧
      (∀ R : ℝ, 0 ≤ R →
        ∫⁻ x in {x : Vec3 | R ≤ ‖x - y‖},
          ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / 4)) ∂μ ≤
            ENNReal.ofReal (Λ * (4 + R ^ 2) * Real.exp (-R ^ 2 / 4))) ∧
      (∀ Δ : ℝ, 0 < Δ →
        ∫⁻ z, ENNReal.ofReal
          ((‖z - y‖ ^ 2 / Δ) * ((4 * Real.pi * Δ)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (4 * Δ)))) ∂μ ≤
            ENNReal.ofReal ((8 * Λ) / Real.pi))) ∧
    (∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (μ : MeasureTheory.Measure Vec3) (y : Vec3) (Λ : ℝ),
        0 ≤ Λ → HasQuadAreaBoundAt μ y Λ →
        ∫⁻ x, ENNReal.ofReal (‖x - y‖ ^ (2 * m) * Real.exp (-‖x - y‖ ^ 2 / 4)) ∂μ ≤
          ENNReal.ofReal (C_m * Λ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H x g χ ρ Δ hχ hρ _
    set v := H + (1 / (2 * Δ)) • x
    have h := real_inner_le_norm g v
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*χ*ρ by positivity)
    nlinarith [mul_nonneg hρ (sq_nonneg (χ*‖v‖ - 4*‖g‖))]
  · intro k
    let b : ℝ := 9/64 - 1/10
    have hb : 0 < b := by unfold b; norm_num
    refine ⟨(k.factorial : ℝ) / b^k, by positivity, ?_⟩
    intro s hs
    rw [zpow_neg, zpow_natCast, ← inv_pow,
      show -(9/64 : ℝ) / s = -(b*s⁻¹) + -(1/10 : ℝ) / s by unfold b; ring,
      Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (polynomial_exp (by positivity) hb k) (Real.exp_pos _).le
  · intro μ y Λ hΛ harea
    refine ⟨?_, fun _ hR => tail hΛ harea hR (by norm_num), ?_⟩
    · intro t ht
      apply (weighted_tail hΛ harea (by norm_num : (0:ℝ) ≤ 3/4)
        (show 0 < 4*t by positivity) (show 0 ≤ (4 * Real.pi * t)⁻¹ by positivity)).trans
      apply ENNReal.ofReal_le_ofReal
      rw [show -(3/4 : ℝ)^2/(4*t) = -9/(64*t) by ring]
      exact le_of_eq (by field_simp; ring)
    · intro t ht
      apply (gaussian_majorant hΛ harea (by positivity : 0 < 8*t)
        (by positivity : 0 ≤ (Real.pi*t)⁻¹) (fun x => curvature_pointwise ht ‖x-y‖)).trans
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  · intro m
    let K := (m.factorial : ℝ) / (1/8 : ℝ)^m
    have hK : 0 < K := by unfold K; positivity
    refine ⟨8*K, by positivity, ?_⟩
    intro μ y Λ hΛ harea
    rw [show 8*K*Λ = K*(Λ*8) by ring]
    apply gaussian_majorant hΛ harea (by norm_num) hK.le
    intro x
    rw [pow_mul, show -‖x-y‖^2/4 = -((1/8)*‖x-y‖^2) + -‖x-y‖^2/8 by ring,
      Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (polynomial_exp (sq_nonneg _) (by norm_num : (0 : ℝ) < 1/8) m) (Real.exp_pos _).le

end MCFAllTimesUniqueness
