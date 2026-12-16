-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of Engine 7: Gluing Area Ratio, `R_j - 3` Shifts, Curvature Forcing, and Subadditivity (Lemma 7.2)
-/

public section

namespace MCFAllTimesUniqueness

private lemma rpow_subadditive_two {p x y : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    simp [Real.zero_rpow (ne_of_gt hp0)]
  · have hsum_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    have hx_le : x / (x + y) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
    have hy_le : y / (x + y) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
    have hxp : x / (x + y) ≤ (x / (x + y)) ^ p := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.zero_rpow (ne_of_gt hp0)]
      · have hpos : 0 < x / (x + y) := div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) hsum_pos
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hx_le hp1
    have hyp : y / (x + y) ≤ (y / (x + y)) ^ p := by
      by_cases hy0 : y = 0
      · subst hy0; simp [Real.zero_rpow (ne_of_gt hp0)]
      · have hpos : 0 < y / (x + y) := div_pos (lt_of_le_of_ne hy (Ne.symm hy0)) hsum_pos
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hy_le hp1
    have h1 : 1 ≤ (x / (x + y)) ^ p + (y / (x + y)) ^ p := by
      have hsum1 : x / (x + y) + y / (x + y) = 1 := by field_simp
      linarith
    have hdivx : (x / (x + y)) ^ p = x ^ p / (x + y) ^ p :=
      Real.div_rpow hx (le_of_lt hsum_pos) p
    have hdivy : (y / (x + y)) ^ p = y ^ p / (x + y) ^ p :=
      Real.div_rpow hy (le_of_lt hsum_pos) p
    rw [hdivx, hdivy, ← add_div] at h1
    have hpow_pos : 0 < (x + y) ^ p := Real.rpow_pos_of_pos hsum_pos p
    exact (one_le_div hpow_pos).mp h1

/-- Proved Engine 7: Lemma 7.2 glued Euclidean area ratio, uniform `R_j - 3` collar and exponent
shifts, capped-radius forcing dominance, and `s ↦ s^{1-θ}` subadditivity. -/
theorem lem_7_2_gluing_radius_shift_and_curved_forcing_proved :
    (∀ (Λ Λ_S C₀ R_j r : ℝ), 0 ≤ Λ → 0 ≤ Λ_S → 0 ≤ C₀ → 0 < R_j → 0 < r →
      (r ≤ R_j → 8 * Λ * r ^ 2 + C₀ * Λ_S * r ^ 2 = (8 * Λ + C₀ * Λ_S) * r ^ 2) ∧
      (R_j < r → 8 * Λ * R_j ^ 2 + C₀ * Λ_S * r ^ 2 ≤ (8 * Λ + C₀ * Λ_S) * r ^ 2)) ∧
    (∃ C_col : ℝ, 0 < C_col ∧ ∀ R : ℝ, 20 ≤ R →
      R ≤ (R - 2) ^ 2 - (R - 3) ^ 2 ∧
      (1 + R) ^ 2 * Real.exp (-(R - 2) ^ 2 / 8) ≤ C_col * Real.exp (-(R - 3) ^ 2 / 8)) ∧
    (∀ η R : ℝ, 0 < η → η < 1 → 12 / η ≤ R →
      (1 - η) * R ^ 2 ≤ (1 - η / 2) * (R - 3) ^ 2 ∧
      Real.exp (-(1 - η / 2) * (R - 3) ^ 2 / 8) ≤ Real.exp (-(1 - η) * R ^ 2 / 8)) ∧
    (∀ (R τ d_g C₅ C_col : ℝ), 20 ≤ R → R ≤ Real.sqrt (4 * τ) → 0 ≤ C₅ → 0 ≤ C_col →
      d_g ≤ Real.sqrt 5 * Real.exp (-R ^ 2 / 8) →
      Real.exp (-τ) ≤ Real.exp (-R ^ 2 / 4) ∧
      Real.exp (-R ^ 2 / 4) < Real.exp (-(R - 3) ^ 2 / 8) ∧
      2 * d_g + C₅ * Real.exp (-τ) + C_col * Real.exp (-(R - 3) ^ 2 / 8) ≤
        (2 * Real.sqrt 5 + C₅ + C_col) * Real.exp (-(R - 3) ^ 2 / 8)) ∧
    (∀ (θ a b c : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a + b + c) ^ (1 - θ) ≤ a ^ (1 - θ) + b ^ (1 - θ) + c ^ (1 - θ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ Λ_S C₀ R_j r hΛ hΛS hC₀ hRj hr
    refine ⟨fun _ => by ring, fun hlt => ?_⟩
    have hsq : R_j ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith
  · refine ⟨1024, by norm_num, ?_⟩
    intro R hR
    have hdiff : R ≤ (R - 2) ^ 2 - (R - 3) ^ 2 := by nlinarith
    refine ⟨hdiff, ?_⟩
    have hexp_split : Real.exp (-(R - 2) ^ 2 / 8) =
        Real.exp (-((R - 2) ^ 2 - (R - 3) ^ 2) / 8) * Real.exp (-(R - 3) ^ 2 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
    have hexp_le : Real.exp (-((R - 2) ^ 2 - (R - 3) ^ 2) / 8) ≤ Real.exp (-R / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpoly : (1 + R) ^ 2 ≤ 1024 * Real.exp (R / 8) := by
      have he3 : (R / 8) ^ 2 / 2 + 1 ≤ Real.exp (R / 8) := by
        have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ R / 8) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        linarith
      nlinarith
    have hmul : (1 + R) ^ 2 * Real.exp (-R / 8) ≤ 1024 := by
      have h1 := mul_le_mul_of_nonneg_right hpoly (le_of_lt (Real.exp_pos (-R / 8)))
      have h2 : Real.exp (R / 8) * Real.exp (-R / 8) = 1 := by
        rw [← Real.exp_add]
        have hz : R / 8 + -R / 8 = 0 := by ring
        rw [hz, Real.exp_zero]
      linarith [show 1024 * Real.exp (R / 8) * Real.exp (-R / 8) = 1024 by rw [mul_assoc, h2, mul_one]]
    calc (1 + R) ^ 2 * Real.exp (-((R - 2) ^ 2 - (R - 3) ^ 2) / 8)
        ≤ (1 + R) ^ 2 * Real.exp (-R / 8) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1024 := hmul
  · intro η R hη hη1 hR
    have hηR : 12 ≤ R * η := (div_le_iff₀ hη).mp hR
    have hηR' : 12 ≤ η * R := by linarith
    have hquad : (1 - η) * R ^ 2 ≤ (1 - η / 2) * (R - 3) ^ 2 := by
      have hident : (1 - η / 2) * (R - 3) ^ 2 - (1 - η) * R ^ 2 =
          (η * R - 12) * R / 2 + 3 * η * R + 9 * (1 - η / 2) := by ring
      have hRpos : 0 < R := by
        have : 12 < R := by nlinarith
        linarith
      nlinarith
    exact ⟨hquad, Real.exp_le_exp.mpr (by linarith)⟩
  · intro R τ d_g C₅ C_col hR hRτ hC₅ hCcol hdg
    have hR2_le : R ^ 2 ≤ 4 * τ := by
      have hsq : R ^ 2 ≤ Real.sqrt (4 * τ) ^ 2 := by nlinarith
      by_cases hτ : 0 ≤ 4 * τ
      · rwa [Real.sq_sqrt hτ] at hsq
      · push Not at hτ
        rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hτ)] at hRτ
        linarith
    have h1 : Real.exp (-τ) ≤ Real.exp (-R ^ 2 / 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-R ^ 2 / 4) < Real.exp (-(R - 3) ^ 2 / 8) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have h3 : Real.exp (-R ^ 2 / 8) ≤ Real.exp (-(R - 3) ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine ⟨h1, h2, ?_⟩
    have hdg' : d_g ≤ Real.sqrt 5 * Real.exp (-(R - 3) ^ 2 / 8) :=
      le_trans hdg (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 5))
    have hτ' : Real.exp (-τ) ≤ Real.exp (-(R - 3) ^ 2 / 8) := le_of_lt (lt_of_le_of_lt h1 h2)
    nlinarith
  · intro θ a b c hθ hθ2 ha hb hc
    have hp0 : 0 < 1 - θ := by linarith
    have hp1 : 1 - θ ≤ 1 := by linarith
    have h1 := rpow_subadditive_two hp0 hp1 (add_nonneg ha hb) hc
    have h2 := rpow_subadditive_two hp0 hp1 ha hb
    linarith

end MCFAllTimesUniqueness
