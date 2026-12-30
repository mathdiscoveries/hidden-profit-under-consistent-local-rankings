/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.SignedModel
public import ConsistentRankingLawsEveryFixedFractionBelowOne.PermLists
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Pairs

/-!
# Lower bounds for at most six names

A directed triangle gives `1/3` at level two. For six names at level three a signed law on four rankings has nonnegative
restrictions to all sets of three names, and a score with a gap gives `1/18`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## The directed triangle -/

/-- The directed cycle on three names with forward price `1 - η`. -/
def triangleMarket (η : ℝ) (h0 : 0 < η) (h1 : η < 1) : Market 3 where
  quoted := Finset.univ.image fun i => s(i, finRotate 3 i)
  price i j := if j = finRotate 3 i then 1 - η else η
  distinct := by decide
  price_pos i j _ := by split <;> linarith
  price_lt_one i j _ := by split <;> linarith
  price_swap i j h := by
    have h2 : (j = finRotate 3 i ∧ i ≠ finRotate 3 j) ∨ (i = finRotate 3 j ∧ j ≠ finRotate 3 i) := by
      revert i j; decide
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [ite_eq_right h4, ite_eq_left h3]; ring
    · rw [ite_eq_left h3, ite_eq_right h4]

theorem pairs_triangle (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    (triangleMarket η h0 h1).pairs = {(0, 1), (0, 2), (1, 2)} := by
  change (Finset.univ.filter fun e : Fin 3 × Fin 3 =>
    e.1 < e.2 ∧ s(e.1, e.2) ∈ Finset.univ.image fun i => s(i, finRotate 3 i)) = _
  decide

/-- Sell each forward contract of the triangle in the amount `1/3`. -/
def shortTriangle : Portfolio 3 where
  position i j := if j = finRotate 3 i then -(1 / 3) else if i = finRotate 3 j then 1 / 3 else 0
  antisymm i j := by
    have h : ¬ (j = finRotate 3 i ∧ i = finRotate 3 j) := by revert i j; decide
    by_cases h1 : j = finRotate 3 i
    · have h2 : i ≠ finRotate 3 j := fun h2 => h ⟨h1, h2⟩
      rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1, neg_neg]
    · by_cases h2 : i = finRotate 3 j
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, neg_zero]

theorem one_third_sub_le (η : ℝ) (h0 : 0 < η) (h1 : η < 1) : 1 / 3 - η ≤ GStar 3 2 := by
  have e1 : (1 : Fin 3) = finRotate 3 0 := by decide
  have e2 : ¬ (2 : Fin 3) = finRotate 3 0 := by decide
  have e3 : (0 : Fin 3) = finRotate 3 2 := by decide
  have e4 : (2 : Fin 3) = finRotate 3 1 := by decide
  have p01 : shortTriangle.position 0 1 = -(1 / 3) := by simp only [shortTriangle]; exact ite_eq_left e1
  have p02 : shortTriangle.position 0 2 = 1 / 3 := by simp only [shortTriangle]; exact (ite_eq_right e2).trans (ite_eq_left e3)
  have p12 : shortTriangle.position 1 2 = -(1 / 3) := by simp only [shortTriangle]; exact ite_eq_left e4
  have q01 : (triangleMarket η h0 h1).price 0 1 = 1 - η := by simp only [triangleMarket]; exact ite_eq_left e1
  have q02 : (triangleMarket η h0 h1).price 0 2 = η := by simp only [triangleMarket]; exact ite_eq_right e2
  have q12 : (triangleMarket η h0 h1).price 1 2 = 1 - η := by simp only [triangleMarket]; exact ite_eq_left e4
  refine le_GStar (triangleMarket η h0 h1) (consistentModel_two _) shortTriangle ?_ fun R => ?_
  · rw [Portfolio.size, pairs_triangle, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, p01, p02, p12]
    norm_num [abs_of_pos]
  · rw [Portfolio.profit, pairs_triangle, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [p01, p02, p12, q01, q02, q12]
    have h2 := R.indicator_le_one 0 1
    have h3 := R.indicator_le_one 1 2
    have h4 := R.indicator_nonneg 0 2
    by_cases h5 : R.above 0 1 ∧ R.above 1 2
    · rw [R.indicator_of_above (R.trans h5.1 h5.2)]; linarith
    · have h6 : R.indicator 0 1 + R.indicator 1 2 ≤ 1 := by
        rcases not_and_or.1 h5 with h | h <;> rw [R.indicator_of_not_above h] <;> linarith
      linarith

theorem one_third_le : 1 / 3 ≤ GStar 3 2 := by
  by_contra h
  push Not at h
  have h1 := GStar_nonneg 3 2
  have h2 := one_third_sub_le ((1 / 3 - GStar 3 2) / 2) (by linarith) (by linarith)
  linarith

/-! ## Six names at level three

Names `0, 1, 2` are the first group and `3, 4, 5` the second group. -/

/-- The coefficients of the score: `-1` for the three pairs `(i, i + 3)` and `1` for the other pairs between the groups. -/
def fenceCoeff (i j : ℕ) : ℤ := if i < 3 ∧ 3 ≤ j then if j = i + 3 then -1 else 1 else 0

/-- The positions of the names in the four rankings of the signed law. -/
def fenceList : Fin 4 → List ℕ :=
  ![[2, 5, 4, 3, 1, 0], [5, 2, 4, 1, 3, 0], [5, 4, 2, 0, 1, 3], [5, 4, 3, 1, 2, 0]]

/-- Twice the weights of the four rankings. -/
def fenceWeight : Fin 4 → ℤ := ![1, 1, 1, -1]

theorem fenceList_isPerm : ∀ q, isPermList 6 (fenceList q) = true := by decide

/-- The four rankings. -/
def fencePerm (q : Fin 4) : Equiv.Perm (Fin 6) := (exists_perm_of_isPermList (fenceList_isPerm q)).choose

theorem fencePerm_val (q : Fin 4) : ∀ i, (fencePerm q i).1 = (fenceList q).getD i 0 :=
  (exists_perm_of_isPermList (fenceList_isPerm q)).choose_spec

/-- The signed law on the four rankings. -/
def fenceLaw (R : Ranking (Fin 6)) : ℝ :=
  open Classical in ∑ q, if R = .ofPerm (fencePerm q) then (fenceWeight q : ℝ) / 2 else 0

theorem sum_fenceLaw (f : Ranking (Fin 6) → ℝ) :
    ∑ R, fenceLaw R * f R = ∑ q, (fenceWeight q : ℝ) / 2 * f (.ofPerm (fencePerm q)) := by
  classical
  simp only [fenceLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]

theorem fence_score_check : ((permLists 6 (List.range 6)).all fun p =>
    decide (-1 ≤ listScore 6 fenceCoeff p)) = true := by decide +kernel

theorem fence_mean_check : ∑ q, fenceWeight q * listScore 6 fenceCoeff (fenceList q) = -3 := by decide +kernel

/-- For three names and each pattern of the three comparisons, the weights of the rankings with that pattern have a
nonnegative sum. -/
theorem fence_triple_check : ∀ a b c : Fin 6, a < b → b < c → ∀ s t u : Bool, 0 ≤ ∑ q, if
    decide ((fenceList q).getD a 0 < (fenceList q).getD b 0) = s ∧
    decide ((fenceList q).getD b 0 < (fenceList q).getD c 0) = t ∧
    decide ((fenceList q).getD a 0 < (fenceList q).getD c 0) = u then fenceWeight q else 0 := by decide +kernel

theorem fence_marginal_three (a b c : Fin 6) (hab : a < b) (hbc : b < c) (ρ : Ranking ({a, b, c} : Finset (Fin 6))) :
    0 ≤ signedMarginal fenceLaw {a, b, c} ρ := by
  classical
  have ha : a ∈ ({a, b, c} : Finset (Fin 6)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Fin 6)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Fin 6)) := by simp
  have h1 : signedMarginal fenceLaw {a, b, c} ρ = ∑ q, (fenceWeight q : ℝ) / 2 *
      if (Ranking.ofPerm (fencePerm q)).toSubset {a, b, c} = ρ then 1 else 0 := by
    rw [← sum_fenceLaw fun R => if R.toSubset {a, b, c} = ρ then 1 else 0]
    simp only [signedMarginal, mul_ite, mul_one, mul_zero]
  have key : ∀ q, (Ranking.ofPerm (fencePerm q)).toSubset {a, b, c} = ρ ↔
      (decide ((fenceList q).getD a 0 < (fenceList q).getD b 0) = decide (ρ.above ⟨a, ha⟩ ⟨b, hb⟩) ∧
      decide ((fenceList q).getD b 0 < (fenceList q).getD c 0) = decide (ρ.above ⟨b, hb⟩ ⟨c, hc⟩) ∧
      decide ((fenceList q).getD a 0 < (fenceList q).getD c 0) = decide (ρ.above ⟨a, ha⟩ ⟨c, hc⟩)) := fun q => by
    simp only [← fencePerm_val, decide_eq_decide]
    have hdef : ∀ i j : ({a, b, c} : Finset (Fin 6)), ((Ranking.ofPerm (fencePerm q)).toSubset {a, b, c}).above i j ↔
        (fencePerm q i.1).1 < (fencePerm q j.1).1 := fun i j => Iff.rfl
    constructor
    · rintro rfl
      exact ⟨(hdef ⟨a, ha⟩ ⟨b, hb⟩).symm, (hdef ⟨b, hb⟩ ⟨c, hc⟩).symm, (hdef ⟨a, ha⟩ ⟨c, hc⟩).symm⟩
    · rintro ⟨h2, h3, h4⟩
      have swap : ∀ i j : ({a, b, c} : Finset (Fin 6)), i ≠ j →
          (((Ranking.ofPerm (fencePerm q)).toSubset {a, b, c}).above i j ↔ ρ.above i j) →
          (((Ranking.ofPerm (fencePerm q)).toSubset {a, b, c}).above j i ↔ ρ.above j i) := fun i j hij h5 => by
        rw [Ranking.above_swap _ hij, Ranking.above_swap _ hij, h5]
      have e1 := (hdef ⟨a, ha⟩ ⟨b, hb⟩).trans h2
      have e2 := (hdef ⟨b, hb⟩ ⟨c, hc⟩).trans h3
      have e3 := (hdef ⟨a, ha⟩ ⟨c, hc⟩).trans h4
      have n1 : (⟨a, ha⟩ : ({a, b, c} : Finset (Fin 6))) ≠ ⟨b, hb⟩ := fun h => hab.ne (congrArg (fun x => x.1) h)
      have n2 : (⟨b, hb⟩ : ({a, b, c} : Finset (Fin 6))) ≠ ⟨c, hc⟩ := fun h => hbc.ne (congrArg (fun x => x.1) h)
      have n3 : (⟨a, ha⟩ : ({a, b, c} : Finset (Fin 6))) ≠ ⟨c, hc⟩ :=
        fun h => (hab.trans hbc).ne (congrArg (fun x => x.1) h)
      have refl : ∀ i, ((Ranking.ofPerm (fencePerm q)).toSubset {a, b, c}).above i i ↔ ρ.above i i := fun i =>
        iff_of_false (Ranking.irrefl _ i) (Ranking.irrefl _ i)
      refine Ranking.ext_above fun i j => ?_
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      exacts [refl _, e1, e3, swap _ _ n1 e1, refl _, e2, swap _ _ n3 e3, swap _ _ n2 e2, refl _]
  have h2 := fence_triple_check a b c hab hbc (decide (ρ.above ⟨a, ha⟩ ⟨b, hb⟩)) (decide (ρ.above ⟨b, hb⟩ ⟨c, hc⟩))
    (decide (ρ.above ⟨a, ha⟩ ⟨c, hc⟩))
  rw [h1]
  have h3 : ∑ q, (fenceWeight q : ℝ) / 2 * (if (Ranking.ofPerm (fencePerm q)).toSubset {a, b, c} = ρ then 1 else 0) =
      ((∑ q, if decide ((fenceList q).getD a 0 < (fenceList q).getD b 0) = decide (ρ.above ⟨a, ha⟩ ⟨b, hb⟩) ∧
        decide ((fenceList q).getD b 0 < (fenceList q).getD c 0) = decide (ρ.above ⟨b, hb⟩ ⟨c, hc⟩) ∧
        decide ((fenceList q).getD a 0 < (fenceList q).getD c 0) = decide (ρ.above ⟨a, ha⟩ ⟨c, hc⟩)
        then fenceWeight q else 0 : ℤ) : ℝ) / 2 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h4 : (Ranking.ofPerm (fencePerm q)).toSubset {a, b, c} = ρ
    · rw [ite_eq_left h4, ite_eq_left ((key q).1 h4), mul_one]
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 ((key q).2 h5), mul_zero, Int.cast_zero, zero_div]
  rw [h3]
  exact div_nonneg (by exact_mod_cast h2) (by norm_num)

/-- A signed law with nonnegative restrictions to a set has nonnegative restrictions to its subsets. -/
theorem signedMarginal_nonneg_of_subset {n : ℕ} (μ : Ranking (Fin n) → ℝ) {A B : Finset (Fin n)} (h : A ⊆ B)
    (hB : ∀ ρ, 0 ≤ signedMarginal μ B ρ) (ρ : Ranking A) : 0 ≤ signedMarginal μ A ρ := by
  classical
  have h1 := sum_signedMarginal_mul μ B fun τ => if τ.restrict h = ρ then 1 else 0
  have h2 : signedMarginal μ A ρ = ∑ R, μ R * if (R.toSubset B).restrict h = ρ then 1 else 0 := by
    simp only [signedMarginal, mul_ite, mul_one, mul_zero]
    rfl
  rw [h2, ← h1]
  exact Finset.sum_nonneg fun τ _ => mul_nonneg (hB τ) (by split <;> norm_num)

theorem fence_marginal (A : Finset (Fin 6)) (hA : A.card ≤ 3) (ρ : Ranking A) : 0 ≤ signedMarginal fenceLaw A ρ := by
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA (by simp)
  refine signedMarginal_nonneg_of_subset _ hAB ?_ ρ
  have h : ∃ a b c : Fin 6, a < b ∧ b < c ∧ B = {a, b, c} := by
    let f := B.orderEmbOfFin hB
    refine ⟨f 0, f 1, f 2, f.lt_iff_lt.2 (by decide), f.lt_iff_lt.2 (by decide), ?_⟩
    refine (Finset.eq_of_subset_of_card_le (s := {f 0, f 1, f 2}) ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact B.orderEmbOfFin_mem hB _
    · rw [hB, card_eq_three.2 ⟨_, _, _, f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide), rfl⟩]
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := h
  exact fence_marginal_three a b c hab hbc

theorem fence_profit (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 21) : (1 / 2 - 21 / 2 * δ) / 9 ≤ GStar 6 3 := by
  have hnorm : ∑ i : Fin 6, ∑ j : Fin 6, |((fenceCoeff i j : ℤ) : ℝ)| = 9 := by
    have h2 : ∑ i : Fin 6, ∑ j : Fin 6, |fenceCoeff i j| = 9 := by decide +kernel
    exact_mod_cast h2
  have hsum : ∑ R, fenceLaw R = 1 := by
    have h2 := sum_fenceLaw fun _ => 1
    simp only [mul_one] at h2
    rw [h2, Fin.sum_univ_four]
    norm_num [fenceWeight]
  have hmean : ∑ R, fenceLaw R * score 0 (fun i j : Fin 6 => ((fenceCoeff i j : ℤ) : ℝ)) R = -(3 / 2) := by
    rw [sum_fenceLaw]
    have h2 := congrArg (Int.cast (R := ℝ)) fence_mean_check
    push_cast at h2
    rw [Finset.sum_congr rfl fun q _ => by rw [listScore_eq fenceCoeff _ (fencePerm_val q)]]
    calc _ = (∑ q, (fenceWeight q : ℝ) * (listScore 6 fenceCoeff (fenceList q) : ℝ)) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by rw [h2]; norm_num
  obtain ⟨M, hM, x, hx, hp⟩ := exists_profit_of_mixed_score (k := 3) (by norm_num) fenceLaw hsum fence_marginal 0
    (fun i j => ((fenceCoeff i j : ℤ) : ℝ)) (fun i => by simp [fenceCoeff]) 9 (-1) (-(3 / 2))
    (-(3 / 2) + 21 / 2 * δ) δ (by rw [hnorm]; simp) (fun R => by
      obtain ⟨σ, rfl⟩ := (Ranking.ofPerm_bijective 6).2 R
      rw [listScore_eq fenceCoeff σ fun i => (permList_getD σ i).symm]
      have h2 := of_decide_eq_true (List.all_eq_true.1 fence_score_check _ (permList_mem σ))
      exact_mod_cast h2) hmean.le h0 (by linarith) (by linarith) (by linarith)
  refine le_GStar M hM x hx fun R => le_trans (le_of_eq ?_) (hp R)
  ring

theorem one_eighteenth_le : 1 / 18 ≤ GStar 6 3 := by
  by_contra h
  push Not at h
  have h1 := GStar_nonneg 6 3
  have h2 := fence_profit ((1 / 18 - GStar 6 3) / 2) (by linarith) (by linarith)
  linarith

end ConsistentRankingLawsEveryFixedFractionBelowOne
