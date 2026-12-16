-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Proofs.RadiusEstimates
public import MCFAllTimesUniqueness.Proofs.Slices

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

open Radii

theorem thm_1_3_delayed_radius_and_polynomial_rates_proved :
    (∀ θ p : ℝ, 0 < p → p < θ → θ < 1 / 2 →
      ∃ c η : ℝ, 0 < η ∧ η < c ∧ c < θ ∧ pExp θ c = p) ∧
    (∀ (E : ℕ → ℝ) (θ η c Q R_in C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            delayedRadius Q R_in (stepAmplitude E) j)) ∧
    (∀ (E : ℕ → ℝ) (d : ℝ → ℝ) (K γ : ℝ),
      0 < K → 0 < γ → Measurable d → (∀ τ, 0 ≤ d τ) →
      Summable (stepAmplitude E) →
      (∀ j : ℕ,
        ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal ((d s) ^ 2) ≤
          ENNReal.ofReal ((stepAmplitude E j) ^ 2)) →
      (∀ m : ℕ, 1 ≤ m → ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-γ)) →
      ∀ m : ℕ, 1 ≤ m →
        ∫⁻ s in Set.Ici (m : ℝ), ENNReal.ofReal (d s) ≤ ENNReal.ofReal (K * (m : ℝ) ^ (-γ))) ∧
    (∀ (v ck : ℝ → ℝ) (C₀ C_gn γ θ_gn ε : ℝ),
      0 < C₀ → 0 < C_gn → 0 < γ → 0 < θ_gn → θ_gn < 1 → θ_gn * γ ≤ ε →
      (∀ τ, 1 ≤ τ → 0 ≤ v τ) →
      (∀ τ, 1 ≤ τ → v τ ≤ C₀ * τ ^ (-γ)) →
      (∀ τ, 1 ≤ τ → ck τ ≤ C_gn * (v τ) ^ (1 - θ_gn)) →
      ∀ τ, 1 ≤ τ → ck τ ≤ (C_gn * C₀ ^ (1 - θ_gn)) * τ ^ (-γ + ε)) ∧
    (∀ (x₀ : Vec3) (t₀ R τStar c₀ : ℝ), 0 < R → 0 < c₀ →
      (∀ p ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τStar)),
        τStar < -Real.log (t₀ - p.2) ∧
        ‖Real.exp ((-Real.log (t₀ - p.2)) / 2) • (p.1 - x₀)‖ ≤ R) ∧
      ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ)) := by
  refine ⟨Slices.exponents, ?_, Slices.integral_tail, Slices.interpolation, Slices.cone⟩
  intro E θ η c Q R C hE hm hs _ he hec hct ht hq hr hC hls
  exact (flat_rates E θ η c Q R C hE hm hs he hec hct ht hq hr hC hls).2

end MCFAllTimesUniqueness
