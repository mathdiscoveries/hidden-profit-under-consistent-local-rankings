/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Gadget

/-!
# From a signed law on bits to a hidden profit

A signed law on bits has nonnegative marginals on all small sets of bits, and a quadratic cost has a mean far below its
minimum. Every value of the bits gives an intended ranking of the names. The image of the signed law, mixed with a small
weight of the uniform law, and the linear score of `Gadget` then give a consistent model with a sure profit.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- The value `0` or `1` of a bit. -/
def bitVal {β : Type} (v : β → Bool) (i : β) : ℝ := if v i then 1 else 0

theorem bitVal_sq {β : Type} (v : β → Bool) (i : β) : bitVal v i ^ 2 = bitVal v i := by
  unfold bitVal; split <;> norm_num

/-- The slot of an anchor or of a bit in the intended ranking. -/
def slotOf {β : Type} (c : ℕ) (col : β → ℕ) (v : β → Bool) : Fin (2 * c + 1) ⊕ β → ℕ :=
  Sum.elim (fun j => 2 * j.1) fun i => 2 * (if v i then c + col i else col i) + 1

/-- **A signed law on bits with a gap gives a hidden profit.** The affine forms have norm at most `R'`, every form uses at
most `U` bits, and every bit occurs in at most `V` forms. -/
theorem exists_profit_of_bits {n k N b₀ R' U V c H Z W : ℕ} {β Λ : Type} [Fintype β] [DecidableEq β] [Fintype Λ]
    (hc : c = U * V + 1) (hH : H = V * R' ^ 2) (hZ : Z = 8 * R' ^ 2 + 5 * H * b₀) (hW : W = Z + 2 * c * (Z + 1))
    (hN : 0 < N) (hk : 2 ≤ k) (hβ : Fintype.card β = b₀ * N) (hΛ : Fintype.card Λ = 4 * N)
    (hn : b₀ * N + 2 * c + 1 ≤ n) (e₀ : Λ → ℝ) (e : Λ → β → ℝ) (hR : ∀ l, |e₀ l| + ∑ i, |e l i| ≤ R')
    (hU : ∀ l, (univ.filter fun i => e l i ≠ 0).card ≤ U) (hV : ∀ i, (univ.filter fun l => e l i ≠ 0).card ≤ V)
    (hmin : ∀ v : β → Bool, (N : ℝ) ≤ ∑ l, affine e₀ e (bitVal v) l ^ 2) (μ : (β → Bool) → ℝ) (hμ1 : ∑ v, μ v = 1)
    (hμQ : ∑ v, μ v * ∑ l, affine e₀ e (bitVal v) l ^ 2 ≤ N / 4)
    (hμ0 : ∀ S : Finset β, S.card ≤ k → ∀ v, 0 ≤ ∑ w ∈ agree S v, μ w) :
    0 < W ∧ ∃ M : Market n, Nonempty (ConsistentModel k M) ∧ ∃ x : Portfolio n, x.size M = 1 ∧
      ∀ R, 1 / (2 * (W : ℝ)) ≤ x.profit M R := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- colours
  obtain ⟨col, hcol, hproper⟩ : ∃ col : β → ℕ, (∀ i, col i < c) ∧
      ∀ i j, i ≠ j → (∃ l, e l i ≠ 0 ∧ e l j ≠ 0) → col i ≠ col j := by
    obtain ⟨col, h1, h2⟩ := exists_colouring (fun i j : β => ∃ l, e l i ≠ 0 ∧ e l j ≠ 0)
      (fun i j ⟨l, h1, h2⟩ => ⟨l, h2, h1⟩) (U * V) fun i => by
        have h3 : (univ.filter fun j => ∃ l, e l i ≠ 0 ∧ e l j ≠ 0) ⊆
            (univ.filter fun l => e l i ≠ 0).biUnion fun l => univ.filter fun j => e l j ≠ 0 := fun j hj => by
          obtain ⟨l, h4, h5⟩ := (mem_filter.1 hj).2
          exact mem_biUnion.2 ⟨l, mem_filter.2 ⟨mem_univ _, h4⟩, mem_filter.2 ⟨mem_univ _, h5⟩⟩
        refine (card_le_card h3).trans ((card_biUnion_le_card_mul _ _ U fun l _ => hU l).trans ?_)
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (hV i)
    exact ⟨col, fun i => hc ▸ h1 i, h2⟩
  -- names
  obtain ⟨g⟩ : Nonempty (Fin (2 * c + 1) ⊕ β ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hβ]; omega)
  let a : ℕ → Fin n := fun j => g (Sum.inl ⟨min j (2 * c), by omega⟩)
  let nm : β → Fin n := fun i => g (Sum.inr i)
  have ha : ∀ (j : ℕ) (hj : j ≤ 2 * c), a j = g (Sum.inl ⟨j, by omega⟩) := fun j hj => by
    simp only [a]; congr 3; exact min_eq_left hj
  have hnm : Function.Injective nm := fun i j h => Sum.inr_injective (g.injective h)
  have hac : ∀ j ≤ 2 * c, ∀ i, a j ≠ nm i := fun j _ i h => by have := g.injective h; cases this
  -- the intended rankings
  let slot : (β → Bool) → Fin n → ℕ := fun v => Function.extend g (slotOf c col v) fun _ => 4 * c + 2
  let rk : (β → Bool) → Ranking (Fin n) := fun v => Ranking.ofSlot (slot v)
  have hslot : ∀ v y, slot v (g y) = slotOf c col v y := fun v y => g.injective.extend_apply _ _ _
  have hsa : ∀ v j, j ≤ 2 * c → slot v (a j) = 2 * j := fun v j hj => by rw [ha j hj, hslot]; rfl
  have hsn : ∀ v i, slot v (nm i) = 2 * (if v i then c + col i else col i) + 1 := fun v i => hslot v _
  have horder : ∀ v, ∀ j < 2 * c, (rk v).above (a j) (a (j + 1)) := fun v j hj =>
    Ranking.ofSlot_above (slot v) (by rw [hsa v j (by omega), hsa v (j + 1) (by omega)]; omega)
  have hind : ∀ v j, j ≤ 2 * c → ∀ i, (rk v).indicator (a j) (nm i) = if j ≤ (if v i then c + col i else col i) then 1 else 0 := by
    intro v j hj i
    by_cases h : j ≤ (if v i then c + col i else col i)
    · rw [ite_eq_left h]
      exact Ranking.indicator_of_above (Ranking.ofSlot_above (slot v) (by rw [hsa v j hj, hsn]; omega))
    · rw [ite_eq_right h]
      exact Ranking.indicator_of_not_above (Ranking.ofSlot_not_above (slot v) (by rw [hsa v j hj, hsn]; omega))
  have hbit : ∀ v i, bitOf (rk v) a c (nm i) = bitVal v i := fun v i => by
    have := hcol i
    rw [bitOf, hind v c (by omega) i, bitVal]
    cases v i
    · simp only [Bool.false_eq_true, ite_false]; exact ite_eq_right (by omega)
    · simp
  have hpen : ∀ v i, penalty (rk v) a c (col i) (nm i) = 0 := fun v i => by
    have := hcol i
    rw [penalty, hind v _ (by omega) i, hind v _ (by omega) i, hind v _ (by omega) i, hind v _ (by omega) i]
    cases v i
    · simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
    · simp only [ite_true]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
  -- the score
  let f : Ranking (Fin n) → ℝ := fun R => (compared a nm col e₀ e c R + H * ∑ i, penalty R a c (col i) (nm i)) +
    ((Z + 1) * N) * ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j)
  have hbase : HasNorm (fun R => compared a nm col e₀ e c R + H * ∑ i, penalty R a c (col i) (nm i)) (Z * N) := by
    have h1 := (hasNorm_compared a nm col e₀ e (hac c (by omega)) hnm hR).add
      ((HasNorm.sum univ _ _ fun i _ => hasNorm_penalty a nm col hac hcol i).smul (H : ℝ))
    refine h1.mono (le_of_eq ?_)
    rw [hΛ, Finset.sum_const, card_univ, hβ, nsmul_eq_mul, Nat.abs_cast, hZ]
    push_cast; ring
  have hfull : HasNorm f (W * N) := by
    have h1 : HasNorm (fun R => ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j)) (∑ _j ∈ range (2 * c), (1 : ℝ)) :=
      HasNorm.sum _ _ _ fun j hj => HasNorm.indicator (by
        have hj' := mem_range.1 hj
        rw [ha j (by omega), ha (j + 1) (by omega)]
        intro h
        have h2 := congrArg Fin.val (Sum.inl_injective (g.injective h))
        simp only at h2; omega)
    refine (hbase.add (h1.smul ((Z + 1) * N : ℝ))).mono (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul, abs_of_nonneg (by positivity), hW]
    push_cast; ring
  have hlow : ∀ R, (N : ℝ) ≤ f R := fun R => by
    by_cases ho : ∀ j < 2 * c, R.above (a j) (a (j + 1))
    · -- ordered anchors
      have h1 := abs_compared_sub_le a nm col e₀ e (R' := (R' : ℝ)) (V := (V : ℝ)) ho hcol hproper hR
        fun i => by exact_mod_cast hV i
      have h2 := (abs_le.1 h1).1
      have h3 : (N : ℝ) ≤ ∑ l, affine e₀ e (fun i => bitOf R a c (nm i)) l ^ 2 := by
        have h4 : (fun i => bitOf R a c (nm i)) = bitVal fun i => decide (R.above (a c) (nm i)) := by
          funext i; simp [bitOf, bitVal, Ranking.indicator]
        rw [h4]; exact hmin _
      have h5 : 0 ≤ ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j) :=
        Finset.sum_nonneg fun _ _ => R.indicator_nonneg _ _
      have h6 : (H : ℝ) = V * R' ^ 2 := by rw [hH]; push_cast; ring
      have h7 : 0 ≤ ((Z : ℝ) + 1) * N * ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j) := by positivity
      simp only [f]
      rw [h6]
      linarith
    · -- two consecutive anchors in the wrong order
      push Not at ho
      obtain ⟨j, hj, hno⟩ := ho
      have h1 : (1 : ℝ) ≤ ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j) := by
        have h2 : a j ≠ a (j + 1) := by
          rw [ha j (by omega), ha (j + 1) (by omega)]
          intro h
          have h2 := congrArg Fin.val (Sum.inl_injective (g.injective h))
          simp only at h2; omega
        rw [← Ranking.indicator_of_above ((R.above_swap h2).2 hno)]
        exact Finset.single_le_sum (f := fun j => R.indicator (a (j + 1)) (a j)) (fun _ _ => R.indicator_nonneg _ _) (mem_range.2 hj)
      have h2 := (abs_le.1 (hbase.abs_le R)).1
      have h3 : ((Z : ℝ) + 1) * N * 1 ≤ ((Z : ℝ) + 1) * N * ∑ j ∈ range (2 * c), R.indicator (a (j + 1)) (a j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      simp only [f]
      linarith
  have hexact : ∀ v, f (rk v) = ∑ l, affine e₀ e (bitVal v) l ^ 2 := fun v => by
    have h1 := abs_compared_sub_le a nm col e₀ e (R' := (R' : ℝ)) (V := (V : ℝ)) (horder v) hcol hproper hR
      fun i => by exact_mod_cast hV i
    simp only [hpen, Finset.sum_const_zero, mul_zero, hbit] at h1
    have h2 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))
    have h3 : ∑ j ∈ range (2 * c), (rk v).indicator (a (j + 1)) (a j) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj' := mem_range.1 hj
      exact Ranking.indicator_of_not_above (Ranking.ofSlot_not_above (slot v)
        (by rw [hsa v j (by omega), hsa v (j + 1) (by omega)]; omega))
    simp only [f, hpen, h3, h2, Finset.sum_const_zero, mul_zero, add_zero]
  -- the signed law on rankings
  let ν : Ranking (Fin n) → ℝ := fun R => ∑ v, if rk v = R then μ v else 0
  have hν : ∀ φ : Ranking (Fin n) → ℝ, ∑ R, ν R * φ R = ∑ v, μ v * φ (rk v) := fun φ => by
    simp only [ν, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq univ, ite_eq_left (mem_univ _)]
  have hν1 : ∑ R, ν R = 1 := by simpa [hμ1] using hν fun _ => 1
  have hν0 : ∀ A : Finset (Fin n), A.card ≤ k → ∀ ρ, 0 ≤ signedMarginal ν A ρ := fun A hA ρ => by
    have h1 : signedMarginal ν A ρ = ∑ v, μ v * if (rk v).toSubset A = ρ then 1 else 0 := by
      rw [← hν fun R => if R.toSubset A = ρ then 1 else 0, signedMarginal]
      exact Finset.sum_congr rfl fun R _ => by split <;> simp
    rw [h1]
    refine sum_mul_nonneg_of_agree (univ.filter fun i => nm i ∈ A) μ _ (fun v => by split <;> norm_num) (fun v v' hv => ?_)
      (hμ0 _ (le_trans (card_le_card_of_injOn nm (fun i hi => (mem_filter.1 (mem_coe.1 hi)).2) hnm.injOn) hA))
    have h2 : (rk v).toSubset A = (rk v').toSubset A := Ranking.ofSlot_toSubset _ _ A fun x hx => by
      by_cases h3 : ∃ y, g y = x
      · obtain ⟨y, rfl⟩ := h3
        rw [hslot, hslot]
        cases y with
        | inl j => rfl
        | inr i => simp only [slotOf, Sum.elim_inr]; rw [hv i (mem_filter.2 ⟨mem_univ _, hx⟩)]
      · simp only [slot]; rw [Function.extend_apply' _ _ _ h3, Function.extend_apply' _ _ _ h3]
    rw [h2]
  -- the conclusion
  have hW0 : 0 < W := by rw [hW, hc]; positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  obtain ⟨κ₀, κ, h0, h1, h2⟩ := hfull
  have hδ : 1 / (4 * (W : ℝ)) * (W * N) = N / 4 := by field_simp
  obtain ⟨M, hM, x, hx, hp⟩ := exists_profit_of_score hk ν hν1 hν0 κ₀ κ h0 (W * N) N (N / 4) (1 / (4 * W)) h1
    (fun R => by rw [← h2]; exact hlow R) (by
      simp only [← h2]
      rw [hν f]
      simp only [hexact]
      exact hμQ) (by positivity) (by positivity) (by rw [div_lt_one (by positivity)]; linarith) (by rw [hδ]; linarith)
  refine ⟨hW0, M, hM, x, hx, fun R => le_trans (le_of_eq ?_) (hp R)⟩
  rw [hδ]; field_simp; ring

end ConsistentRankingLawsEveryFixedFractionBelowOne
