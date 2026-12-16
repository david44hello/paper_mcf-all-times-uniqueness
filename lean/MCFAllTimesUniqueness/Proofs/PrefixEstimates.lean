-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import MCFAllTimesUniqueness.Proofs.RadiusEstimates

@[expose] public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness.Radii

open MCFAllTimesUniqueness.Delayed Finset Real

/-- Prefix estimates do not use any gradient inequality beyond the specified prefix. -/
theorem prefix_estimate {θ η c Q R₀ C : ℝ}
    (he : 0 < η) (hec : η < c) (hct : c < θ) (ht : θ < 1/2)
    (hq : 1 < Q) (hC : 0 < C) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (E R b B : ℕ → ℝ) (N : ℕ),
    (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ ε →
    (∀ j, 0 ≤ b j) →
    (∀ j, 0 ≤ B j) → (∀ j, B j ^ (Q^2 : ℝ) ≤ B (j+1)) →
    weight R₀ ^ (kappaExp η c) ≤ B 0 →
    (∀ j, b j ^ (kappaExp η c) ≤ B j) →
    weight (R 0) = max (stepAmplitude E 0) (max (weight R₀) (b 0)) →
    (∀ j, weight (R (j+1)) =
      max (stepAmplitude E (j+1)) (max (weight (R j) ^ (Q^2 : ℝ)) (b (j+1)))) →
    (∀ j ≤ N, E (j+1) ^ (1-θ) ≤ C * (stepAmplitude E j +
      Real.exp (-(1-η)*(R j)^2/8) + (b j ^ 2) ^ (1-θ))) →
    ∑ j ∈ range (N+1), stepAmplitude E j ≤
      2 * (L * E 0 ^ pExp θ c + ∑ j ∈ range (N+1), B j) := by
  obtain ⟨hp, hpt, hslack, hk⟩ := calibration he hec hct ht
  have hκ : 1 ≤ kappaExp η c := hk ▸ exponent_ge_one ht hslack
  have hk0 : 0 ≤ kappaExp η c := by linarith
  let q := Q^2
  have hq' : 1 < q := by unfold q; nlinarith
  let δ := (1/2 : ℝ) ^ (q-1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (inv_pos.mpr (by linarith))
  have hcontr : δ ^ (q-1) ≤ 1/2 :=
    (Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : q-1 ≠ 0)).le
  let K := (3*C) ^ ((1-pExp θ c)/(1-θ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(K+1)/pExp θ c, δ^2, by positivity, by positivity, by nlinarith, ?_⟩
  intro E R b B N hE hm hs hb hB hBq hB0 hBb hinit hrec hls
  let Z := fun j => weight (R j) ^ kappaExp η c
  have hZ (j : ℕ) : 0 ≤ Z j := Real.rpow_nonneg (weight_pos _).le _
  have hmax (j : ℕ) : stepAmplitude E j ≤ δ :=
    (amp_bound hE hm j).trans ((Real.sqrt_le_iff).mpr ⟨hδ.le, hs⟩)
  have hpow (j : ℕ) : stepAmplitude E j ^ kappaExp η c ≤ stepAmplitude E j :=
    Real.rpow_le_self_of_le_one (Real.sqrt_nonneg _) ((hmax j).trans hδ'.le) hκ
  have hdom (j : ℕ) : stepAmplitude E j ≤ weight (R j) ∧ b j ≤ weight (R j) := by
    cases j with
    | zero => rw [hinit]; exact ⟨le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
    | succ j => rw [hrec]; exact ⟨le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
  refine finite_length (Z := Z) hp (by linarith) hK hq' hδ hδ'.le hcontr hE
    (fun _ => Real.sqrt_nonneg _) hmax hZ hB hBq (fun j _ => amp_sq hm j) ?_ ?_ ?_
  · unfold Z; rw [hinit]
    rcases max_choice (stepAmplitude E 0) (max (weight R₀) (b 0)) with h | h
    · rw [h]; exact (hpow _).trans (le_max_left _ _)
    · rw [h]
      rcases max_choice (weight R₀) (b 0) with h' | h'
      · rw [h']; exact hB0.trans (le_max_right _ _)
      · rw [h']; exact (hBb _).trans (le_max_right _ _)
  · intro j
    unfold Z; rw [hrec]
    rcases max_choice (stepAmplitude E (j+1)) (max (weight (R j) ^ (Q^2 : ℝ)) (b (j+1))) with h | h
    · rw [h]; exact (hpow _).trans (le_max_left _ _)
    · rw [h]
      apply le_trans _ (le_max_right _ _)
      rcases max_choice (weight (R j) ^ (Q^2 : ℝ)) (b (j+1)) with h' | h'
      · rw [h', ← Real.rpow_mul (weight_pos _).le, mul_comm (Q^2 : ℝ),
          Real.rpow_mul (weight_pos _).le]
        exact le_max_left _ _
      · rw [h']; exact (hBb _).trans (le_max_right _ _)
  · intro j hj
    have hraw := hls j hj
    rw [← weight_pow] at hraw
    have hle : weight (R j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (R j)])
    have h := reduce_ls hp hpt ht he.le hslack hC (hE _) (hdom j).1 (weight_pos _).le hle
      (sq_nonneg _) (pow_le_pow_left₀ (hb j) (hdom j).2 2) hraw
    rw [hk] at h
    exact h

noncomputable def source (x r : ℝ) (j : ℕ) : ℝ := x * r^j

lemma source_step {x r q : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 1 < q) (h : x^(q-1) ≤ r) (j : ℕ) :
    source x r j ^ q ≤ source x r (j+1) := by
  have hu : source x r j ≤ x := mul_le_of_le_one_right hx.le (pow_le_one₀ hr hr')
  have hl : 0 ≤ source x r j := mul_nonneg hx.le (pow_nonneg hr _)
  apply (contract_power hl hu hq).trans
  apply (mul_le_mul_of_nonneg_right h hl).trans
  unfold source; rw [pow_succ]; exact le_of_eq (by ring)

lemma source_sum {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) :
    ∑ j ∈ range N, source x r j ≤ x / (1-r) := by
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr hr'
  rw [Nat.Ico_zero_eq_range, pow_zero] at hg
  unfold source
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hg hx).trans_eq (by ring)

lemma initial_source {Q R κ : ℝ} (hq : 1 < Q) (hr : 0 < R) (hk : 0 < κ) :
    ∃ I : ℕ → ℝ, (∀ j, 0 ≤ I j) ∧ (∀ j, I j ^ (Q^2 : ℝ) ≤ I (j+1)) ∧
      weight R ^ κ ≤ I 0 ∧ ∀ N : ℕ, ∑ j ∈ range N, I j ≤
        Real.exp (-(κ/8)*R^2) / (1-Real.exp (-(κ/8)*(Q^2-1)*R^2)) := by
  let x := weight R ^ κ
  let r := x ^ (Q^2-1)
  have hq' : 1 < Q^2 := by nlinarith
  have hx : 0 < x := Real.rpow_pos_of_pos (weight_pos _) _
  have hx1 : x < 1 := Real.rpow_lt_one (weight_pos _).le (weight_lt hr) hk
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx _
  have hr1 : r < 1 := Real.rpow_lt_one hx.le hx1 (by linarith)
  have hex : x = Real.exp (-(κ/8)*R^2) := by
    unfold x; rw [weight_pow]; congr 1; ring
  have her : r = Real.exp (-(κ/8)*(Q^2-1)*R^2) := by
    unfold r; rw [hex, ← Real.exp_mul]; congr 1; ring
  refine ⟨source x r, fun j => mul_nonneg hx.le (pow_nonneg hr0.le j),
    source_step hx hr0.le hr1.le hq' le_rfl, ?_, ?_⟩
  · simp [source, x]
  · intro N
    rw [← hex, ← her]
    exact source_sum hx.le hr0.le hr1 N

lemma cap_source {Q t σ κ : ℝ} (hq : 1 < Q) (ht : 0 < t)
    (hshift : 1/(Q^2-1) ≤ t) (hσ : 0 < σ) (hσ' : σ ≤ κ/2) :
    ∃ J : ℕ → ℝ, (∀ j, 0 ≤ J j) ∧ (∀ j, J j ^ (Q^2 : ℝ) ≤ J (j+1)) ∧
      (∀ j, capTerm t j ^ κ ≤ J j) ∧ ∀ N : ℕ, ∑ j ∈ range N, J j ≤
        (1-Real.exp (-σ))⁻¹ * Real.exp (-σ*t) := by
  let x := Real.exp (-σ*t)
  let r := Real.exp (-σ)
  have hx : 0 < x := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq' : 1 < Q^2 := by nlinarith
  have hh : x^(Q^2-1) ≤ r := by
    unfold x r
    rw [← Real.exp_mul, Real.exp_le_exp]
    rw [div_le_iff₀ (by linarith : 0 < Q^2-1)] at hshift
    linarith [mul_le_mul_of_nonneg_left hshift hσ.le]
  refine ⟨source x r, fun j => mul_nonneg hx.le (pow_nonneg hr.le j),
    source_step hx hr.le hr'.le hq' hh, ?_, ?_⟩
  · intro j
    unfold capTerm source x r
    rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hσ' (show 0 ≤ t+j by positivity)]
  · intro N
    exact (source_sum hx.le hr.le hr' N).trans_eq (by rw [div_eq_mul_inv, mul_comm])

lemma kappa_pos {η c θ : ℝ} (hec : η < c) (hct : c < θ) (ht : θ < 1/2) :
    0 < kappaExp η c := div_pos (by linarith) (by linarith)

theorem flat_prefix : ∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∃ (C₆ δStar : ℝ), 0 < C₆ ∧ 0 < δStar ∧ δStar < 1 ∧
        (∀ (E : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ δStar →
          DiscreteLojasiewiczPrefix E θ η Q R_in C n →
          ∑ j ∈ Finset.range (n + 1), stepAmplitude E j ≤
            2 * (C₆ * (E 0) ^ pExp θ c + BConst η c Q R_in)) ∧
        (∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
          Filter.Tendsto E Filter.atTop (nhds 0) →
          DiscreteLojasiewiczAll E θ η Q R_in C →
          Summable (stepAmplitude E)) := by
  intro θ η c Q R C he hec hct ht hq hr hC
  have hk := kappa_pos hec hct ht
  obtain ⟨L, ε, hL, hε, hε', hproof⟩ := prefix_estimate (R₀ := R) he hec hct ht hq hC
  obtain ⟨I, hI, hIq, hI0, hsum⟩ := initial_source hq hr hk
  refine ⟨L, ε, hL, hε, hε', ?_, ?_⟩
  · intro E n hE hm hs hls
    obtain ⟨h₀, hrec⟩ := flat_rec (by linarith : 0 ≤ Q) hr.le (amp_le_one hE hm (hs.trans_lt hε'))
    have hh := hproof E (delayedRadius Q R (stepAmplitude E)) (fun _ => 0) I n hE hm hs
      (fun _ => le_rfl) hI hIq hI0 (fun j => by rw [Real.zero_rpow hk.ne']; exact hI j)
      (by rw [max_eq_left (weight_pos R).le]; exact h₀)
      (fun j => by rw [max_eq_left (Real.rpow_nonneg (weight_pos _).le _)]; exact hrec j)
      (fun j hj => by
        rw [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.zero_rpow (by linarith : 1-θ ≠ 0), add_zero]
        exact hls j hj)
    have hb : ∑ j ∈ range (n+1), I j ≤ BConst η c Q R := hsum _
    linarith
  · intro E hE hm hs _ hls
    exact (flat_rates E θ η c Q R C hE hm hs he hec hct ht hq hr hC hls).1

theorem curved_prefix : ∀ (θ η c Q R_in τ_shift C : ℝ),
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
          Summable (stepAmplitude E)) := by
  intro θ η c Q R t C he hec hct ht hq hr hshift ht0 hC
  have hk := kappa_pos hec hct ht
  have hσ : 0 < sigmaExp θ η c := lt_min (div_pos (by linarith) (by linarith))
    (mul_pos (by norm_num) (div_pos hk (by norm_num)))
  have hσ' : sigmaExp θ η c ≤ kappaExp η c/2 :=
    (min_le_right _ (4*hExp η c)).trans_eq (by unfold hExp; ring)
  obtain ⟨L, ε, hL, hε, hε', hproof⟩ := prefix_estimate (R₀ := R) he hec hct ht hq hC
  obtain ⟨I, hI, hIq, hI0, hsum⟩ := initial_source hq hr hk
  obtain ⟨J, hJ, hJq, hJb, hsum'⟩ := cap_source hq ht0 hshift hσ hσ'
  let B := fun j => max (I j) (J j)
  have hB (j) : 0 ≤ B j := (hI _).trans (le_max_left _ _)
  have hBq (j) : B j ^ (Q^2 : ℝ) ≤ B (j+1) := by
    unfold B
    rcases max_choice (I j) (J j) with h | h
    · rw [h]; exact (hIq _).trans (le_max_left _ _)
    · rw [h]; exact (hJq _).trans (le_max_right _ _)
  refine ⟨L, ε, hL, hε, hε', ?_, ?_⟩
  · intro E n hE hm hs hls
    obtain ⟨h₀, hrec⟩ := curved_rec (by linarith : 0 ≤ Q) hr.le ht0.le
      (amp_le_one hE hm (hs.trans_lt hε'))
    have hh := hproof E (cappedDelayedRadius Q R t (stepAmplitude E)) (capTerm t) B n hE hm hs
      (fun _ => (Real.exp_pos _).le) hB hBq (hI0.trans (le_max_left _ _))
      (fun j => (hJb j).trans (le_max_right _ _))
      (by rw [cap_term_start]; exact h₀) hrec
      (fun j hj => by rw [cap_term_pow]; exact hls j hj)
    have hb : ∑ j ∈ range (n+1), B j ≤ ∑ j ∈ range (n+1), (I j + J j) :=
      sum_le_sum (fun i _ => max_le (le_add_of_nonneg_right (hJ i)) (le_add_of_nonneg_left (hI i)))
    rw [sum_add_distrib] at hb
    have hi : ∑ j ∈ range (n+1), I j ≤ BConst η c Q R := hsum _
    linarith [hsum' (n+1)]
  · intro E hE hm hs _ hls
    exact (curved_rates E θ η c Q R t C hE hm hs he hec hct ht hq hr hshift ht0 hC hls).1

end MCFAllTimesUniqueness.Radii
