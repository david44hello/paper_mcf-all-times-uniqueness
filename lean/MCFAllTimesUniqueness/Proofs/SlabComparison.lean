-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Proof of Engine 3: Diverging Slab Margins, Overlapping Junctions, and Rescaled Propagation (Prop. 4.1)
-/

public section

namespace MCFAllTimesUniqueness

/-- Proved Engine 3: Proposition 4.1 diverging per-slab margins, retained radius, overlapping
slab-junction lag, and Section 5 rescaled propagation factor. -/
theorem prop_4_1_diverging_slab_margins_and_junctions_proved :
    (∀ (U μ h A₀ : ℝ), 0 < U → U < 1 → 0 < μ → μ < 1 → 0 < h → 0 < A₀ →
      let J : ℕ := Nat.ceil (U / h)
      1 ≤ J ∧
      (∀ R : ℝ, 4 * (J : ℝ) * A₀ / μ < R →
        let Δ_R : ℝ := μ * R / (2 * (J : ℝ))
        A₀ + Δ_R < μ * R / (J : ℝ) ∧
        (1 - 3 * μ / 4) * R < R - (J : ℝ) * (A₀ + Δ_R) ∧
        (1 - μ) * R < (1 - 3 * μ / 4) * R) ∧
      Filter.Tendsto (fun R : ℝ => μ * R / (2 * (J : ℝ))) Filter.atTop Filter.atTop ∧
      (∀ tStar : ℝ, 0 < tStar → tStar < U → ∀ t ∈ Set.Icc tStar U,
        min tStar (h / 2) ≤ t - max 0 (t - h / 2) ∧
        t - max 0 (t - h / 2) ≤ h / 2 ∧
        0 ≤ max 0 (t - h / 2) ∧ max 0 (t - h / 2) < t)) ∧
    (∀ (ζ Q R_j R_next Δ ε_weak : ℝ),
      0 < ζ → ζ < 1 / 10 → 1 < Q → Q < (1 - 2 * ζ) * Real.exp (2 / 5) →
      0 < R_j → R_next ≤ Q * R_j → 4 / 5 ≤ Δ → Δ ≤ 6 / 5 → 0 < ε_weak →
      Q * R_j < (1 - 2 * ζ) * Real.exp (Δ / 2) * R_j ∧
      R_next < (1 - 2 * ζ) * Real.exp (Δ / 2) * R_j ∧
      Real.exp (Δ / 2) * (ε_weak / (4 * Real.exp 1)) ≤ ε_weak / 4) := by
  constructor
  · intro U μ h A₀ hU hU1 hμ hμ1 hh hA₀
    dsimp only
    set J : ℕ := Nat.ceil (U / h)
    have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : U / h ≤ 0 := Nat.ceil_eq_zero.mp h0
      have hpos : 0 < U / h := div_pos hU hh
      linarith)
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ1)
    refine ⟨hJ1, ?_, ?_, ?_⟩
    · intro R hR
      have hA_lt : A₀ < μ * R / (4 * (J : ℝ)) := by
        have h1 : 4 * (J : ℝ) * A₀ < R * μ := (div_lt_iff₀ hμ).mp hR
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hRpos : 0 < R := lt_trans (by positivity) hR
      refine ⟨?_, ?_, ?_⟩
      · have h1 : μ * R / (4 * (J : ℝ)) + μ * R / (2 * (J : ℝ)) < μ * R / (J : ℝ) := by
          have h2 : μ * R / (J : ℝ) - (μ * R / (4 * (J : ℝ)) + μ * R / (2 * (J : ℝ))) =
              μ * R / (4 * (J : ℝ)) := by field_simp; ring
          have hpos : 0 < μ * R / (4 * (J : ℝ)) := by positivity
          linarith
        linarith
      · have h1 : (J : ℝ) * (A₀ + μ * R / (2 * (J : ℝ))) = (J : ℝ) * A₀ + μ * R / 2 := by
          field_simp
        have h2 : (J : ℝ) * A₀ < μ * R / 4 := by
          have h3 : 4 * (J : ℝ) * A₀ < R * μ := (div_lt_iff₀ hμ).mp hR
          linarith
        linarith
      · nlinarith
    · have hcoeff : 0 < μ / (2 * (J : ℝ)) := by positivity
      have heq : (fun R : ℝ => μ * R / (2 * (J : ℝ))) = fun R : ℝ => (μ / (2 * (J : ℝ))) * R := by
        ext R; ring
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop hcoeff Filter.tendsto_id
    · intro tStar htStar htStarU t ht
      have ht_ge : tStar ≤ t := ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le htStar ht_ge
      refine ⟨?_, ?_, le_max_left _ _, ?_⟩
      · rcases le_total (t - h / 2) 0 with hle | hge
        · rw [max_eq_left hle, sub_zero]
          exact le_trans (min_le_left _ _) ht_ge
        · rw [max_eq_right hge]
          have : t - (t - h / 2) = h / 2 := by ring
          rw [this]
          exact min_le_right _ _
      · have : t - h / 2 ≤ max 0 (t - h / 2) := le_max_right _ _
        linarith
      · exact max_lt ht_pos (by linarith)
  · intro ζ Q R_j R_next Δ ε_weak hζ hζ10 hQ1 hQlt hRj hRnext hΔlo hΔhi hεw
    have hexp_mono : Real.exp (2 / 5 : ℝ) ≤ Real.exp (Δ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h12ζ : 0 < 1 - 2 * ζ := by linarith
    have hQlt2 : Q < (1 - 2 * ζ) * Real.exp (Δ / 2) :=
      lt_of_lt_of_le hQlt (mul_le_mul_of_nonneg_left hexp_mono (le_of_lt h12ζ))
    have h1 : Q * R_j < (1 - 2 * ζ) * Real.exp (Δ / 2) * R_j :=
      mul_lt_mul_of_pos_right hQlt2 hRj
    refine ⟨h1, lt_of_le_of_lt hRnext h1, ?_⟩
    have hexp1 : Real.exp (Δ / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hdiv : Real.exp (Δ / 2) / Real.exp 1 ≤ 1 := (div_le_one hexp1_pos).mpr hexp1
    have heq : Real.exp (Δ / 2) * (ε_weak / (4 * Real.exp 1)) =
        (Real.exp (Δ / 2) / Real.exp 1) * (ε_weak / 4) := by field_simp
    rw [heq]
    nlinarith

end MCFAllTimesUniqueness
