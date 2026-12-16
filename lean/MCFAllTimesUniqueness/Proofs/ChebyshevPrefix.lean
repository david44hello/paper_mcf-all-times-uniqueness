-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Proofs.PrefixEstimates
public import MCFAllTimesUniqueness.Proofs.Slices

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

open Radii

lemma delayed_closed : ∀ (Q R_in : ℝ) (a : ℕ → ℝ), 1 < Q → 0 < R_in → (∀ j, 0 ≤ a j) →
      (∀ j, delayedRadius Q R_in a j ≤ Q ^ j * R_in) ∧
      (∀ j i, i ≤ j → 0 < a i → delayedRadius Q R_in a j ≤ Q ^ (j - i) * rawSliceRadius (a i)) ∧
      (∀ j, delayedRadius Q R_in a j = Q ^ j * R_in ∨
        ∃ i ≤ j, 0 < a i ∧ delayedRadius Q R_in a j = Q ^ (j - i) * rawSliceRadius (a i)) := by
  intro Q R a hq _ _
  have hq0 : 0 ≤ Q := by linarith
  have hprop (j) : delayedRadius Q R a (j+1) ≤ Q * delayedRadius Q R a j := by
    rw [delayedRadius]
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hself (i) (hi : 0 < a i) : delayedRadius Q R a i ≤ rawSliceRadius (a i) := by
    cases i with
    | zero => rw [delayedRadius, ite_eq_left hi]; exact min_le_right _ _
    | succ j => rw [delayedRadius, ite_eq_left hi]; exact min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j
    induction j with
    | zero =>
      rw [delayedRadius, pow_zero, one_mul]
      split
      · exact min_le_left _ _
      · exact le_rfl
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (hprop j).trans (mul_le_mul_of_nonneg_left ih hq0)
  · intro j i hij hi
    induction j, hij using Nat.le_induction with
    | base => simpa using hself i hi
    | succ j hj ih =>
      rw [Nat.succ_sub hj, pow_succ', mul_assoc]
      exact (hprop j).trans (mul_le_mul_of_nonneg_left ih hq0)
  · intro j
    induction j with
    | zero =>
      rw [delayedRadius, pow_zero, one_mul]
      split_ifs with h
      · rcases min_choice R (rawSliceRadius (a 0)) with h₁ | h₁
        · exact Or.inl h₁
        · exact Or.inr ⟨0, le_rfl, h, by simpa using h₁⟩
      · exact Or.inl rfl
    | succ j ih =>
      by_cases h : delayedRadius Q R a (j+1) = Q * delayedRadius Q R a j
      · rw [h]
        rcases ih with h₁ | ⟨i, hi, ha, h₁⟩
        · left; rw [h₁, pow_succ', mul_assoc]
        · right; refine ⟨i, Nat.le_succ_of_le hi, ha, ?_⟩
          rw [h₁, Nat.succ_sub hi, pow_succ', mul_assoc]
      · rw [delayedRadius] at h ⊢
        split_ifs at h ⊢ with hpos
        · right
          refine ⟨j+1, le_rfl, hpos, ?_⟩
          rw [Nat.sub_self, pow_zero, one_mul]
          exact (min_choice _ _).resolve_left h
        · exact False.elim (h rfl)

theorem sec_5_chebyshev_regular_slice_and_prefix_summability_proved :
    (∀ (Treg : Set ℝ) (d : ℝ → ℝ) (j : ℕ) (a : ℝ),
      0 ≤ a → Measurable d → (∀ τ, 0 ≤ d τ) →
      MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0 →
      (∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
        ENNReal.ofReal (a ^ 2)) →
      ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ Treg,
        d τ ≤ Real.sqrt 5 * a ∧ (a = 0 → d τ = 0)) ∧
    (∀ (j : ℕ) (τ₁ τ₂ : ℝ),
      τ₁ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) →
      τ₂ ∈ Set.Icc (((j + 1 : ℕ) : ℝ) + 1 / 5) (((j + 1 : ℕ) : ℝ) + 2 / 5) →
      4 / 5 ≤ τ₂ - τ₁ ∧ τ₂ - τ₁ ≤ 6 / 5 ∧
      1 - Real.exp (-(1 / 5 : ℝ)) ≤ 1 - Real.exp (-(τ₂ - τ₁)) ∧
      1 - Real.exp (-(τ₂ - τ₁)) ≤ 1 - Real.exp (-2)) ∧
    (∀ (Q R_in : ℝ) (a : ℕ → ℝ), 1 < Q → 0 < R_in → (∀ j, 0 ≤ a j) →
      (∀ j, delayedRadius Q R_in a j ≤ Q ^ j * R_in) ∧
      (∀ j i, i ≤ j → 0 < a i → delayedRadius Q R_in a j ≤ Q ^ (j - i) * rawSliceRadius (a i)) ∧
      (∀ j, delayedRadius Q R_in a j = Q ^ j * R_in ∨
        ∃ i ≤ j, 0 < a i ∧ delayedRadius Q R_in a j = Q ^ (j - i) * rawSliceRadius (a i))) ∧
    (∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∃ (C₆ δStar : ℝ), 0 < C₆ ∧ 0 < δStar ∧ δStar < 1 ∧
        (∀ (E : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ δStar →
          DiscreteLojasiewiczPrefix E θ η Q R_in C n →
          ∑ j ∈ Finset.range (n + 1), stepAmplitude E j ≤
            2 * (C₆ * (E 0) ^ pExp θ c + BConst η c Q R_in)) ∧
        (∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
          Filter.Tendsto E Filter.atTop (nhds 0) →
          DiscreteLojasiewiczAll E θ η Q R_in C →
          Summable (stepAmplitude E))) ∧
    (∀ L : ℝ, 2 < L → ∃ i : ℕ, ((i : ℝ) + 1 < L ∧ L ≤ (i : ℝ) + 2) ∧
      ∀ τ_i ∈ Set.Icc ((i : ℝ) + 1 / 5) ((i : ℝ) + 2 / 5), L - τ_i ≤ 9 / 5 ∧ L - τ_i < 2) := by
  exact ⟨Slices.select_regular, Slices.spacing, delayed_closed, flat_prefix, Slices.stop⟩

end MCFAllTimesUniqueness
