/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Pairs

/-!
# From a signed law and a score to a hidden profit

A signed law of total mass one on the rankings of all names, whose restrictions to all sets of at most `k` names are
nonnegative, gives a `k`-consistent model of every market whose prices are its probabilities on the quoted pairs. Let
`k ≥ 2`. If the signed mean of a linear score is below its minimum, the law is mixed with a small positive weight of the
uniform law, so that all prices lie strictly between zero and one. In the market with these prices some portfolio makes a
sure profit.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- The signed mass that restriction to `A` puts on the ranking `ρ`. -/
def signedMarginal {n : ℕ} (μ : Ranking (Fin n) → ℝ) (A : Finset (Fin n)) (ρ : Ranking A) : ℝ :=
  open Classical in ∑ R, if R.toSubset A = ρ then μ R else 0

/-- The signed mean of `[i ≺ j]`. -/
def signedProb {n : ℕ} (μ : Ranking (Fin n) → ℝ) (i j : Fin n) : ℝ := ∑ R, μ R * R.indicator i j

theorem sum_signedMarginal_mul {n : ℕ} (μ : Ranking (Fin n) → ℝ) (A : Finset (Fin n)) (φ : Ranking A → ℝ) :
    ∑ ρ, signedMarginal μ A ρ * φ ρ = ∑ R, μ R * φ (R.toSubset A) := by
  classical
  simp only [signedMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_eq_single (R.toSubset A)]
  · simp
  · intro ρ _ h; rw [ite_eq_right h.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- A signed law with nonnegative restrictions gives a consistent model for its own pair probabilities. -/
theorem consistentModel_of_signed {n k : ℕ} (μ : Ranking (Fin n) → ℝ) (h1 : ∑ R, μ R = 1)
    (h0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal μ A ρ) (M : Market n)
    (hM : ∀ i j, s(i, j) ∈ M.quoted → signedProb μ i j = M.price i j) : Nonempty (ConsistentModel k M) := by
  classical
  have hs : ∀ A : Finset (Fin n), ∑ ρ, signedMarginal μ A ρ = 1 := fun A => by
    have := sum_signedMarginal_mul μ A fun _ => 1
    simpa [h1] using this
  refine ⟨⟨fun A hA => lawOfWeights (signedMarginal μ A) (h0 A hA) (hs A), ?_, ?_⟩⟩
  · intro A hA i j hij
    rw [prob_above]
    simp only [lawOfWeights_toReal]
    rw [sum_signedMarginal_mul, ← hM i.1 j.1 hij]
    rfl
  · intro A B hA hBA
    refine PMF.ext fun ρ => ?_
    rw [PMF.map_apply, tsum_fintype]
    have h2 : ∀ σ : Ranking A, (if ρ = σ.restrict hBA then lawOfWeights (signedMarginal μ A) (h0 A hA) (hs A) σ
        else 0) = ENNReal.ofReal (signedMarginal μ A σ * if σ.restrict hBA = ρ then 1 else 0) := fun σ => by
      by_cases h : σ.restrict hBA = ρ
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]; rfl
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero, ENNReal.ofReal_zero]
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, ← ENNReal.ofReal_sum_of_nonneg fun σ _ =>
      mul_nonneg (h0 A hA σ) (by split <;> norm_num), sum_signedMarginal_mul]
    change _ = ENNReal.ofReal (signedMarginal μ B ρ)
    congr 1
    rw [signedMarginal]
    refine Finset.sum_congr rfl fun R _ => ?_
    change μ R * (if R.toSubset B = ρ then 1 else 0) = _
    split <;> simp

theorem signedProb_swap {n : ℕ} (μ : Ranking (Fin n) → ℝ) (h1 : ∑ R, μ R = 1) {i j : Fin n} (hij : i ≠ j) :
    signedProb μ j i = 1 - signedProb μ i j := by
  simp only [signedProb, Ranking.indicator_swap _ hij, mul_sub, mul_one, Finset.sum_sub_distrib, h1]

theorem signedProb_nonneg {n k : ℕ} (hk : 2 ≤ k) (μ : Ranking (Fin n) → ℝ)
    (h0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal μ A ρ) (i j : Fin n) : 0 ≤ signedProb μ i j := by
  have h := sum_signedMarginal_mul μ {i, j} fun ρ =>
    ρ.indicator ⟨i, mem_insert_self i _⟩ ⟨j, mem_insert_of_mem (mem_singleton_self j)⟩
  rw [show signedProb μ i j = _ from h.symm]
  exact Finset.sum_nonneg fun ρ _ => mul_nonneg (h0 _ (card_le_two.trans hk) ρ) (ρ.indicator_nonneg _ _)

/-- A double sum over names, grouped by unordered pairs. -/
theorem sum_sum_eq_sum_lt {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2), (f e.1 e.2 + f e.2 e.1) := by
  rw [← Fintype.sum_prod_type', Finset.sum_add_distrib]
  have h : ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2), f e.2 e.1 =
      ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.2 < e.1), f e.1 e.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [h, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy e.1 e.2 with h | h | h
  · simp [h, h.not_gt]
  · simp [h, hf]
  · simp [h, h.not_gt]

/-- The uniform weight on all rankings. -/
def uniformWeight (n : ℕ) : ℝ := ((Fintype.card (Ranking (Fin n)) : ℕ) : ℝ)⁻¹

theorem uniformWeight_pos (n : ℕ) : 0 < uniformWeight n :=
  inv_pos.2 (by exact_mod_cast Fintype.card_pos)

theorem sum_uniformWeight (n : ℕ) : ∑ _R : Ranking (Fin n), uniformWeight n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

theorem exists_ranking_above {n : ℕ} {i j : Fin n} (hij : i ≠ j) : ∃ R : Ranking (Fin n), R.above i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨.ofPerm (Equiv.refl _), h⟩
  · exact ⟨.ofPerm Fin.revPerm, Fin.rev_lt_rev.2 h⟩

theorem signedProb_uniform_pos {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    0 < signedProb (fun _ : Ranking (Fin n) => uniformWeight n) i j := by
  obtain ⟨R, hR⟩ := exists_ranking_above hij
  refine Finset.sum_pos' (fun R _ => mul_nonneg (uniformWeight_pos n).le (R.indicator_nonneg _ _))
    ⟨R, mem_univ _, ?_⟩
  rw [Ranking.indicator_of_above hR, mul_one]
  exact uniformWeight_pos n

/-- The linear score with constant `κ₀` and coefficients `κ`. -/
def score {n : ℕ} (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ) (R : Ranking (Fin n)) : ℝ :=
  κ₀ + ∑ i, ∑ j, κ i j * R.indicator i j

theorem sum_mul_score {n : ℕ} (μ : Ranking (Fin n) → ℝ) (h1 : ∑ R, μ R = 1) (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ) :
    ∑ R, μ R * score κ₀ κ R = κ₀ + ∑ i, ∑ j, κ i j * signedProb μ i j := by
  simp only [score, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  congr 1
  simp only [Finset.mul_sum, signedProb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun R _ => by ring

theorem abs_score_le {n : ℕ} (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ) (R : Ranking (Fin n)) :
    |score κ₀ κ R| ≤ |κ₀| + ∑ i, ∑ j, |κ i j| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))))
  rw [abs_mul, abs_of_nonneg (R.indicator_nonneg i j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (R.indicator_le_one i j)

/-- **A score with a gap gives a hidden profit.** The score is at least `g` in every ranking. The signed law is mixed with
weight `δ` of the uniform law, so that all prices lie strictly between zero and one, and `e'` bounds the mean of the
score after mixing. -/
theorem exists_profit_of_mixed_score {n k : ℕ} (hk : 2 ≤ k) (μ : Ranking (Fin n) → ℝ) (h1 : ∑ R, μ R = 1)
    (h0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal μ A ρ)
    (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ) (hκ : ∀ i, κ i i = 0) (Λ g e e' δ : ℝ) (hΛ : |κ₀| + ∑ i, ∑ j, |κ i j| ≤ Λ)
    (hg : ∀ R, g ≤ score κ₀ κ R) (he : ∑ R, μ R * score κ₀ κ R ≤ e) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he' : (1 - δ) * e + δ * Λ ≤ e') (hgap : e' < g) :
    ∃ M : Market n, Nonempty (ConsistentModel k M) ∧ ∃ x : Portfolio n, x.size M = 1 ∧
      ∀ R, (g - e') / Λ ≤ x.profit M R := by
  classical
  let ν : Ranking (Fin n) → ℝ := fun R => (1 - δ) * μ R + δ * uniformWeight n
  have hδ : 0 < 1 - δ := by linarith
  have hν1 : ∑ R, ν R = 1 := by
    simp only [ν, Finset.sum_add_distrib, ← Finset.mul_sum, h1, sum_uniformWeight]; ring
  have hν0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal ν A ρ := fun A hA ρ => by
    have h2 : signedMarginal ν A ρ = (1 - δ) * signedMarginal μ A ρ +
        δ * signedMarginal (fun _ => uniformWeight n) A ρ := by
      simp only [signedMarginal, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => by split <;> simp [ν]
    rw [h2]
    refine add_nonneg (mul_nonneg hδ.le (h0 A hA ρ)) (mul_nonneg hδ0.le (Finset.sum_nonneg fun R _ => ?_))
    split
    · exact (uniformWeight_pos n).le
    · exact le_rfl
  have hprob : ∀ i j, signedProb ν i j = (1 - δ) * signedProb μ i j +
      δ * signedProb (fun _ => uniformWeight n) i j := fun i j => by
    simp only [signedProb, ν, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => by ring
  have hpos : ∀ i j, i ≠ j → 0 < signedProb ν i j := fun i j hij => by
    rw [hprob]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hδ.le (signedProb_nonneg hk μ h0 i j))
      (mul_pos hδ0 (signedProb_uniform_pos hij))
  have hE : ∀ i j : Fin n, s(i, j) ∈ (univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag) ↔ i ≠ j :=
    fun i j => by simp
  let M : Market n :=
    { quoted := (univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag
      price := signedProb ν
      distinct := fun e he => (mem_filter.1 he).2
      price_pos := fun i j h => hpos i j ((hE i j).1 h)
      price_lt_one := fun i j h => by
        have h2 := hpos j i ((hE i j).1 h).symm
        rw [signedProb_swap ν hν1 ((hE i j).1 h)] at h2
        linarith
      price_swap := fun i j h => signedProb_swap ν hν1 ((hE i j).1 h) }
  have hpairs : M.pairs = (univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2 := by
    ext e
    simp only [Market.pairs, mem_filter, mem_univ, true_and, M]
    exact ⟨fun h => h.1, fun h => ⟨h, by simpa using h.ne⟩⟩
  let Γ : ℝ := ∑ e ∈ M.pairs, |κ e.1 e.2 - κ e.2 e.1|
  -- the score minus its mean, as a sum over unordered pairs
  have hdiff : ∀ R : Ranking (Fin n), score κ₀ κ R - ∑ R, ν R * score κ₀ κ R =
      ∑ e ∈ M.pairs, (κ e.1 e.2 - κ e.2 e.1) * (R.indicator e.1 e.2 - signedProb ν e.1 e.2) := fun R => by
    rw [sum_mul_score ν hν1, score, add_sub_add_left_eq_sub, sum_sum_eq_sum_lt _ fun i => by rw [hκ, zero_mul],
      sum_sum_eq_sum_lt _ fun i => by rw [hκ, zero_mul], ← Finset.sum_sub_distrib, hpairs]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne := (mem_filter.1 he).2.ne
    rw [R.indicator_swap hne, signedProb_swap ν hν1 hne]
    ring
  have hmean : ∑ R, ν R * score κ₀ κ R ≤ e' := by
    have h2 : ∑ R, ν R * score κ₀ κ R = (1 - δ) * ∑ R, μ R * score κ₀ κ R +
        δ * ∑ R, uniformWeight n * score κ₀ κ R := by
      simp only [ν, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => by ring
    have h3 : ∑ R, uniformWeight n * score κ₀ κ R ≤ Λ := by
      calc ∑ R, uniformWeight n * score κ₀ κ R ≤ ∑ _R : Ranking (Fin n), uniformWeight n * Λ :=
            Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans ((abs_score_le κ₀ κ R).trans hΛ)) (uniformWeight_pos n).le
        _ = Λ := by rw [← Finset.sum_mul, sum_uniformWeight, one_mul]
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left he hδ.le, mul_le_mul_of_nonneg_left h3 hδ0.le]
  have hgap' : ∀ R : Ranking (Fin n), g - e' ≤
      ∑ e ∈ M.pairs, (κ e.1 e.2 - κ e.2 e.1) * (R.indicator e.1 e.2 - signedProb ν e.1 e.2) := fun R => by
    rw [← hdiff R]; linarith [hg R]
  have hΓΛ : Γ ≤ Λ := by
    refine le_trans ?_ hΛ
    rw [sum_sum_eq_sum_lt (fun i j => |κ i j|) fun i => by rw [hκ, abs_zero], ← hpairs]
    exact le_add_of_nonneg_of_le (abs_nonneg _) (Finset.sum_le_sum fun e _ => abs_sub _ _)
  have hΓ0 : 0 < Γ := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun h => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => abs_nonneg _).1 h.symm
    have h3 := hgap' (.ofPerm (Equiv.refl _))
    rw [Finset.sum_eq_zero fun e he => by rw [abs_eq_zero.1 (h2 e he), zero_mul]] at h3
    linarith
  refine ⟨M, consistentModel_of_signed ν hν1 hν0 M fun i j _ => rfl,
    ⟨fun i j => (κ i j - κ j i) / Γ, fun i j => by ring⟩, ?_, fun R => ?_⟩
  · simp only [Portfolio.size, abs_div, abs_of_pos hΓ0, ← Finset.sum_div]
    exact div_self hΓ0.ne'
  · calc (g - e') / Λ ≤ (g - e') / Γ := div_le_div_of_nonneg_left (by linarith) hΓ0 hΓΛ
      _ ≤ (∑ e ∈ M.pairs, (κ e.1 e.2 - κ e.2 e.1) * (R.indicator e.1 e.2 - signedProb ν e.1 e.2)) / Γ :=
          div_le_div_of_nonneg_right (hgap' R) hΓ0.le
      _ = _ := by
          rw [Portfolio.profit, Finset.sum_div]
          exact Finset.sum_congr rfl fun e _ => by simp only [M]; ring

/-- The case of an upper bound `e ≥ 0` for the signed mean, where `e + δ Λ` is an upper bound after mixing. -/
theorem exists_profit_of_score {n k : ℕ} (hk : 2 ≤ k) (μ : Ranking (Fin n) → ℝ) (h1 : ∑ R, μ R = 1)
    (h0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal μ A ρ)
    (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ) (hκ : ∀ i, κ i i = 0) (Λ g e δ : ℝ) (hΛ : |κ₀| + ∑ i, ∑ j, |κ i j| ≤ Λ)
    (hg : ∀ R, g ≤ score κ₀ κ R) (he : ∑ R, μ R * score κ₀ κ R ≤ e) (he0 : 0 ≤ e) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : e + δ * Λ < g) :
    ∃ M : Market n, Nonempty (ConsistentModel k M) ∧ ∃ x : Portfolio n, x.size M = 1 ∧
      ∀ R, (g - (e + δ * Λ)) / Λ ≤ x.profit M R :=
  exists_profit_of_mixed_score hk μ h1 h0 κ₀ κ hκ Λ g e (e + δ * Λ) δ hΛ hg he hδ0 hδ1
    (by linarith [mul_nonneg hδ0.le he0]) hgap

end ConsistentRankingLawsEveryFixedFractionBelowOne
