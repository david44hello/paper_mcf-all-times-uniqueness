-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Proofs.PrefixEstimates

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

open Radii

lemma capped_closed : ∀ (Q R_in τ_shift : ℝ) (a : ℕ → ℝ),
      1 < Q → 0 < R_in → 1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → (∀ j, 0 ≤ a j) →
      (∀ j, curvedMaxRadius τ_shift (j + 1) ≤ Q * curvedMaxRadius τ_shift j) ∧
      (∀ j, cappedDelayedRadius Q R_in τ_shift a j =
        min (delayedRadius Q R_in a j) (curvedMaxRadius τ_shift j)) := by
  intro Q R t a hq _ hshift ht _
  have hq0 : 0 < Q := by linarith
  have hcap (j : ℕ) : curvedMaxRadius t (j + 1) ≤ Q * curvedMaxRadius t j := by
    unfold curvedMaxRadius
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by nlinarith : 0 < Q^2-1)] at hshift
    push_cast
    linarith [mul_nonneg (by nlinarith : 0 ≤ Q^2-1) (Nat.cast_nonneg (α := ℝ) j)]
  refine ⟨hcap, ?_⟩
  intro j
  induction j with
  | zero =>
    rw [cappedDelayedRadius, delayedRadius]
    split
    · exact min_right_comm _ _ _
    · rfl
  | succ j ih =>
    rw [cappedDelayedRadius, delayedRadius, ih, mul_min_of_nonneg _ _ hq0.le,
      min_assoc _ (Q * curvedMaxRadius t j) (curvedMaxRadius t (j+1)), min_eq_right (hcap j)]
    split
    · exact min_right_comm _ _ _
    · rfl

lemma forcing_decay : ∃ C_f : ℝ, 0 < C_f ∧ ∀ (τ_shift : ℝ) (j : ℕ), 1 ≤ τ_shift →
      Real.sqrt (4 * (τ_shift + (j : ℝ) + 1)) * Real.exp (-(τ_shift + (j : ℝ))) ≤
        C_f * Real.exp (-τ_shift / 2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro t j ht
  let u := t + (j : ℝ)
  have hu : 0 < u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hbound : Real.sqrt (4 * (u+1)) ≤ 2 * Real.exp (u/2) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.exp_half, Real.sq_sqrt (Real.exp_pos u).le]
    exact ⟨by positivity, by linarith [Real.add_one_le_exp u]⟩
  calc
    _ ≤ 2 * Real.exp (u/2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = 2 * Real.exp (-u/2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      unfold u; linarith [Nat.cast_nonneg (α := ℝ) j]

theorem lem_7_3_curved_capped_radii_and_curved_rates_proved :
    (∀ (Q R_in τ_shift : ℝ) (a : ℕ → ℝ),
      1 < Q → 0 < R_in → 1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → (∀ j, 0 ≤ a j) →
      (∀ j, curvedMaxRadius τ_shift (j + 1) ≤ Q * curvedMaxRadius τ_shift j) ∧
      (∀ j, cappedDelayedRadius Q R_in τ_shift a j =
        min (delayedRadius Q R_in a j) (curvedMaxRadius τ_shift j))) ∧
    (∃ C_f : ℝ, 0 < C_f ∧ ∀ (τ_shift : ℝ) (j : ℕ), 1 ≤ τ_shift →
      Real.sqrt (4 * (τ_shift + (j : ℝ) + 1)) * Real.exp (-(τ_shift + (j : ℝ))) ≤
        C_f * Real.exp (-τ_shift / 2)) ∧
    (∀ (θ η c Q R_in τ_shift C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      ∃ (C₆ δStar : ℝ), 0 < C₆ ∧ 0 < δStar ∧ δStar < 1 ∧
        (∀ (E : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ δStar →
          CurvedDiscreteLojasiewiczPrefix E θ η Q R_in τ_shift C n →
          ∑ j ∈ Finset.range (n + 1), stepAmplitude E j ≤
            2 * (C₆ * (E 0) ^ pExp θ c + BConst η c Q R_in +
              (1 - Real.exp (-sigmaExp θ η c))⁻¹ * Real.exp (-sigmaExp θ η c * τ_shift))) ∧
        (∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
          Filter.Tendsto E Filter.atTop (nhds 0) →
          CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
          Summable (stepAmplitude E))) ∧
    (∀ (E : ℕ → ℝ) (θ η c Q R_in τ_shift C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j)) := by
  refine ⟨capped_closed, forcing_decay, curved_prefix, ?_⟩
  intro E θ η c Q R t C hE hm hs _ he hec hct ht hq hr hshift ht0 hC hls
  exact (curved_rates E θ η c Q R t C hE hm hs he hec hct ht hq hr hshift ht0 hC hls).2

end MCFAllTimesUniqueness
