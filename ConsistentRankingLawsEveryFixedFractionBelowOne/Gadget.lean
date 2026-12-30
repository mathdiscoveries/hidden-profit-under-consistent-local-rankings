/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.SignedModel
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Correction

/-!
# A quadratic cost on bits as a linear score on rankings

There is one name for each bit, and there are `2c + 1` anchor names. The bits that occur together in a square have
different colours. A name of colour `j` that stands for the value zero goes into the gap after anchor `j`, and a name that
stands for the value one goes into the gap after anchor `c + j`. On such placements the product of two bits of
different colours is a linear expression in comparisons. Penalties for wrong placements and for wrong anchors are added. The
score then equals the cost on the intended rankings, and it is at least `N` on every ranking if the cost is at least `N` at
every bit vector (`Realize`).
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Linear scores with a norm bound -/

/-- The function `f` on rankings is a constant plus a combination of comparisons of distinct names, and the sum of the
absolute values of the constant and the coefficients is at most `Λ`. -/
def HasNorm {n : ℕ} (f : Ranking (Fin n) → ℝ) (Λ : ℝ) : Prop :=
  ∃ (κ₀ : ℝ) (κ : Fin n → Fin n → ℝ), (∀ i, κ i i = 0) ∧ |κ₀| + ∑ i, ∑ j, |κ i j| ≤ Λ ∧ ∀ R, f R = score κ₀ κ R

section Norm

variable {n : ℕ} {f g : Ranking (Fin n) → ℝ} {Λ Λ' : ℝ}

theorem HasNorm.abs_le (h : HasNorm f Λ) (R : Ranking (Fin n)) : |f R| ≤ Λ := by
  obtain ⟨κ₀, κ, -, h1, h2⟩ := h
  rw [h2]; exact (abs_score_le κ₀ κ R).trans h1

theorem HasNorm.mono (h : HasNorm f Λ) (hΛ : Λ ≤ Λ') : HasNorm f Λ' := by
  obtain ⟨κ₀, κ, h0, h1, h2⟩ := h
  exact ⟨κ₀, κ, h0, h1.trans hΛ, h2⟩

theorem HasNorm.const (a : ℝ) : HasNorm (fun _ : Ranking (Fin n) => a) |a| :=
  ⟨a, fun _ _ => 0, fun _ => rfl, by simp, fun R => by simp [score]⟩

theorem HasNorm.add (hf : HasNorm f Λ) (hg : HasNorm g Λ') : HasNorm (fun R => f R + g R) (Λ + Λ') := by
  obtain ⟨κ₀, κ, h0, h1, h2⟩ := hf
  obtain ⟨μ₀, μ, k0, k1, k2⟩ := hg
  refine ⟨κ₀ + μ₀, fun i j => κ i j + μ i j, fun i => by dsimp only; rw [h0, k0, add_zero], ?_, fun R => ?_⟩
  · have h3 : ∑ i, ∑ j, |κ i j + μ i j| ≤ ∑ i, ∑ j, |κ i j| + ∑ i, ∑ j, |μ i j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_add_le _ _
    have := abs_add_le κ₀ μ₀
    linarith
  · dsimp only; rw [h2, k2]; simp only [score, add_mul, Finset.sum_add_distrib]; ring

theorem HasNorm.smul (a : ℝ) (hf : HasNorm f Λ) : HasNorm (fun R => a * f R) (|a| * Λ) := by
  obtain ⟨κ₀, κ, h0, h1, h2⟩ := hf
  refine ⟨a * κ₀, fun i j => a * κ i j, fun i => by dsimp only; rw [h0, mul_zero], ?_, fun R => ?_⟩
  · simp only [abs_mul, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · dsimp only; rw [h2]; simp only [score, mul_add, Finset.mul_sum, mul_assoc]

theorem HasNorm.sub (hf : HasNorm f Λ) (hg : HasNorm g Λ') : HasNorm (fun R => f R - g R) (Λ + Λ') := by
  have h := hf.add (hg.smul (-1))
  simp only [abs_neg, abs_one, one_mul, neg_mul, ← sub_eq_add_neg] at h
  exact h

theorem HasNorm.sum {α : Type} (s : Finset α) (F : α → Ranking (Fin n) → ℝ) (Λ : α → ℝ) (h : ∀ a ∈ s, HasNorm (F a) (Λ a)) :
    HasNorm (fun R => ∑ a ∈ s, F a R) (∑ a ∈ s, Λ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasNorm.const (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem HasNorm.indicator {i j : Fin n} (hij : i ≠ j) : HasNorm (fun R => R.indicator i j) 1 := by
  refine ⟨0, fun i' j' => if i' = i ∧ j' = j then 1 else 0, fun i' => ?_, ?_, fun R => ?_⟩
  · exact ite_eq_right fun h => hij (h.1.symm.trans h.2)
  · have : ∀ i' j' : Fin n, |(if i' = i ∧ j' = j then (1 : ℝ) else 0)| = if i' = i then (if j' = j then 1 else 0) else 0 :=
      fun i' j' => by split_ifs <;> simp_all
    simp [this]
  · have : ∀ i' j' : Fin n, (if i' = i ∧ j' = j then (1 : ℝ) else 0) * R.indicator i' j' =
        if i' = i then (if j' = j then R.indicator i' j' else 0) else 0 := fun i' j' => by split_ifs <;> simp_all
    simp [score, this]

end Norm

/-! ## Rankings with prescribed gaps -/

/-- The ranking by slots. Names in the same slot are in the order of their numbers. -/
def Ranking.ofSlot {n : ℕ} (s : Fin n → ℕ) : Ranking (Fin n) where
  above i j := s i < s j ∨ (s i = s j ∧ i < j)
  isStrictTotalOrder :=
    { irrefl := fun i h => by rcases h with h | h <;> omega
      trans := fun i j k h1 h2 => by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      trichotomous := fun i j h1 h2 => by simp only [not_or, not_and] at h1 h2; omega }

theorem Ranking.ofSlot_above {n : ℕ} (s : Fin n → ℕ) {i j : Fin n} (h : s i < s j) : (Ranking.ofSlot s).above i j := Or.inl h

theorem Ranking.ofSlot_not_above {n : ℕ} (s : Fin n → ℕ) {i j : Fin n} (h : s j < s i) : ¬ (Ranking.ofSlot s).above i j := by
  intro h1; rcases h1 with h1 | h1 <;> omega

/-- The restriction to `A` depends only on the slots of the names in `A`. -/
theorem Ranking.ofSlot_toSubset {n : ℕ} (s s' : Fin n → ℕ) (A : Finset (Fin n)) (h : ∀ i ∈ A, s i = s' i) :
    (Ranking.ofSlot s).toSubset A = (Ranking.ofSlot s').toSubset A :=
  Ranking.ext_above fun i j => by
    change (s i.1 < s j.1 ∨ (s i.1 = s j.1 ∧ i.1 < j.1)) ↔ (s' i.1 < s' j.1 ∨ (s' i.1 = s' j.1 ∧ i.1 < j.1))
    rw [h _ i.2, h _ j.2]

/-! ## Colours -/

/-- **Greedy colouring.** If the relation is symmetric and every element is related to at most `m` elements, then `m + 1`
colours suffice to give distinct related elements different colours. -/
theorem exists_colouring {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r] (hr : ∀ i j, r i j → r j i)
    (m : ℕ) (hm : ∀ i, (univ.filter fun j => r i j).card ≤ m) :
    ∃ col : α → ℕ, (∀ i, col i < m + 1) ∧ ∀ i j, i ≠ j → r i j → col i ≠ col j := by
  have key : ∀ s : Finset α, ∃ col : α → ℕ, (∀ i, col i < m + 1) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i j → col i ≠ col j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Nat.succ_pos m, by simp⟩
    | insert a s ha ih =>
      obtain ⟨col, h1, h2⟩ := ih
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ range (m + 1), x ∉ (univ.filter fun j => r a j).image col := by
        by_contra hcon
        push Not at hcon
        have h3 := card_le_card (show range (m + 1) ⊆ _ from fun x hx => hcon x hx)
        rw [card_range] at h3
        have := hm a
        have := card_image_le (s := univ.filter fun j => r a j) (f := col)
        omega
      have hx2 : ∀ j, r a j → col j ≠ x := fun j hj h => hx' (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, h⟩)
      refine ⟨Function.update col a x, fun i => ?_, fun i hi j hj hij hrij => ?_⟩
      · by_cases h : i = a
        · subst h; rw [Function.update_self]; exact mem_range.1 hx
        · rw [Function.update_of_ne h]; exact h1 i
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
          exact (hx2 j hrij).symm
        · by_cases hja : j = a
          · subst hja
            rw [Function.update_self, Function.update_of_ne hij]
            exact hx2 i (hr _ _ hrij)
          · rw [Function.update_of_ne hia, Function.update_of_ne hja]
            exact h2 i ((mem_insert.1 hi).resolve_left hia) j ((mem_insert.1 hj).resolve_left hja) hij hrij
  obtain ⟨col, h1, h2⟩ := key univ
  exact ⟨col, h1, fun i j => h2 i (mem_univ _) j (mem_univ _)⟩

/-! ## Placements between ordered anchors -/

section Place

variable {n c : ℕ} (R : Ranking (Fin n)) (a : ℕ → Fin n)

/-- The number that is one for a name after the middle anchor, and zero otherwise. -/
def bitOf (c : ℕ) (x : Fin n) : ℝ := R.indicator (a c) x

/-- The penalty of the name `x` with colour `j`. -/
def penalty (c j : ℕ) (x : Fin n) : ℝ :=
  1 - (R.indicator (a j) x - R.indicator (a (j + 1)) x) - (R.indicator (a (c + j)) x - R.indicator (a (c + j + 1)) x)

variable {R a} (ho : ∀ j < 2 * c, R.above (a j) (a (j + 1)))
include ho

theorem anchor_above {j k : ℕ} (hjk : j < k) (hk : k ≤ 2 * c) : R.above (a j) (a k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | h
    · exact R.trans (ih h (by omega)) (ho k (by omega))
    · subst h; exact ho j (by omega)

theorem above_of_anchor {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 * c) {x : Fin n} (h : R.above (a k) x) : R.above (a j) x := by
  rcases Nat.lt_or_eq_of_le hjk with h1 | h1
  · exact R.trans (anchor_above ho h1 hk) h
  · exact h1 ▸ h

/-- A name has penalty one, or it has penalty zero and lies in one of its two gaps. -/
theorem penalty_cases {j : ℕ} (hj : j < c) (x : Fin n) : penalty R a c j x = 1 ∨ (penalty R a c j x = 0 ∧
    ((R.above (a j) x ∧ ¬ R.above (a (j + 1)) x) ∨ (R.above (a (c + j)) x ∧ ¬ R.above (a (c + j + 1)) x))) := by
  have h1 : R.above (a (j + 1)) x → R.above (a j) x := above_of_anchor ho (by omega) (by omega)
  have h2 : R.above (a (c + j)) x → R.above (a (j + 1)) x := above_of_anchor ho (by omega) (by omega)
  have h3 : R.above (a (c + j + 1)) x → R.above (a (c + j)) x := above_of_anchor ho (by omega) (by omega)
  simp only [penalty, Ranking.indicator]
  by_cases k1 : R.above (a j) x <;> by_cases k2 : R.above (a (j + 1)) x <;> by_cases k3 : R.above (a (c + j)) x <;>
    by_cases k4 : R.above (a (c + j + 1)) x <;> simp_all

/-- For names without penalty the comparison gives the product of the bits. -/
theorem product_eq {i j : ℕ} (hij : i < j) (hj : j < c) {x y : Fin n}
    (hx : (R.above (a i) x ∧ ¬ R.above (a (i + 1)) x) ∨ (R.above (a (c + i)) x ∧ ¬ R.above (a (c + i + 1)) x))
    (hy : (R.above (a j) y ∧ ¬ R.above (a (j + 1)) y) ∨ (R.above (a (c + j)) y ∧ ¬ R.above (a (c + j + 1)) y)) :
    bitOf R a c x - R.indicator y x = bitOf R a c x * bitOf R a c y := by
  -- a name that is not below an anchor is above it or is that anchor
  have hle : ∀ {p q : ℕ} {u v : Fin n}, p ≤ q → q ≤ 2 * c → ¬ R.above (a p) u → R.above (a q) v → R.above u v := by
    intro p q u v hpq hq h1 h2
    have h3 := above_of_anchor ho hpq hq h2
    by_cases h4 : u = a p
    · rw [h4]; exact h3
    · exact R.trans (not_not.1 fun h5 => h1 ((R.above_swap h4).2 h5)) h3
  simp only [bitOf]
  rcases hx with hx | hx
  · have h1 : ¬ R.above (a c) x := fun h => hx.2 (above_of_anchor ho (by omega) (by omega) h)
    have h2 : R.above x y := by
      rcases hy with hy | hy
      · exact hle (show i + 1 ≤ j by omega) (by omega) hx.2 hy.1
      · exact hle (show i + 1 ≤ c + j by omega) (by omega) hx.2 hy.1
    rw [Ranking.indicator_of_not_above h1, Ranking.indicator_of_not_above fun h => R.irrefl _ (R.trans h h2)]; ring
  · have h1 : R.above (a c) x := above_of_anchor ho (by omega) (by omega) hx.1
    rcases hy with hy | hy
    · have h2 : ¬ R.above (a c) y := fun h => hy.2 (above_of_anchor ho (by omega) (by omega) h)
      have h3 : R.above y x := hle (show j + 1 ≤ c + i by omega) (by omega) hy.2 hx.1
      rw [Ranking.indicator_of_above h1, Ranking.indicator_of_not_above h2, Ranking.indicator_of_above h3]; ring
    · have h2 : R.above (a c) y := above_of_anchor ho (by omega) (by omega) hy.1
      have h3 : R.above x y := hle (show c + i + 1 ≤ c + j by omega) (by omega) hx.2 hy.1
      rw [Ranking.indicator_of_above h1, Ranking.indicator_of_above h2,
        Ranking.indicator_of_not_above fun h => R.irrefl _ (R.trans h h3)]; ring

end Place

/-! ## The score -/

section Score

variable {n c : ℕ} {β Λ : Type} [Fintype β] [DecidableEq β] [Fintype Λ] (a : ℕ → Fin n) (nm : β → Fin n) (col : β → ℕ)
  (e₀ : Λ → ℝ) (e : Λ → β → ℝ)

/-- The affine form `l` at the point `v`. -/
def affine (v : β → ℝ) (l : Λ) : ℝ := e₀ l + ∑ i, e l i * v i

/-- The comparison that replaces the product of the bits `i` and `j`. -/
def pairTerm (c : ℕ) (i j : β) (R : Ranking (Fin n)) : ℝ :=
  if col i < col j then bitOf R a c (nm i) - R.indicator (nm j) (nm i) else bitOf R a c (nm j) - R.indicator (nm i) (nm j)

/-- The quadratic cost, with comparisons instead of bits and products. -/
def compared (c : ℕ) (R : Ranking (Fin n)) : ℝ :=
  ∑ l, (e₀ l ^ 2 + ∑ i, (2 * e₀ l * e l i + e l i ^ 2) * bitOf R a c (nm i) +
    ∑ i, ∑ j ∈ univ.erase i, e l i * e l j * pairTerm a nm col c i j R)

omit [Fintype Λ] in
theorem sq_affine {v : β → ℝ} (hv : ∀ i, v i ^ 2 = v i) (l : Λ) : affine e₀ e v l ^ 2 =
    e₀ l ^ 2 + ∑ i, (2 * e₀ l * e l i + e l i ^ 2) * v i + ∑ i, ∑ j ∈ univ.erase i, e l i * e l j * (v i * v j) := by
  have h1 : (∑ i, e l i * v i) ^ 2 = ∑ i, e l i ^ 2 * v i + ∑ i, ∑ j ∈ univ.erase i, e l i * e l j * (v i * v j) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    congr 1
    · rw [show e l i * v i * (e l i * v i) = e l i ^ 2 * v i ^ 2 by ring, hv]
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [affine, add_sq, h1, Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib]
  have h2 : ∑ i, 2 * e₀ l * (e l i * v i) = ∑ i, 2 * e₀ l * e l i * v i := Finset.sum_congr rfl fun i _ => by ring
  rw [h2]; ring

theorem bitOf_sq (R : Ranking (Fin n)) (x : Fin n) : bitOf R a c x ^ 2 = bitOf R a c x := by
  unfold bitOf Ranking.indicator; split <;> norm_num

theorem bitOf_cases (R : Ranking (Fin n)) (x : Fin n) : bitOf R a c x = 0 ∨ bitOf R a c x = 1 := by
  unfold bitOf Ranking.indicator; split <;> simp

omit [Fintype β] [DecidableEq β] in
/-- **Errors are paid by penalties.** -/
theorem abs_pairTerm_sub_le {R : Ranking (Fin n)} (ho : ∀ j < 2 * c, R.above (a j) (a (j + 1))) (hcol : ∀ i, col i < c)
    {i j : β} (hne : col i ≠ col j) :
    |pairTerm a nm col c i j R - bitOf R a c (nm i) * bitOf R a c (nm j)| ≤
      penalty R a c (col i) (nm i) + penalty R a c (col j) (nm j) := by
  -- the statement for a pair whose first colour is smaller
  have key : ∀ i j : β, col i < col j → |bitOf R a c (nm i) - R.indicator (nm j) (nm i) -
      bitOf R a c (nm i) * bitOf R a c (nm j)| ≤ penalty R a c (col i) (nm i) + penalty R a c (col j) (nm j) := by
    intro i j hlt
    have h1 : |bitOf R a c (nm i) - R.indicator (nm j) (nm i) - bitOf R a c (nm i) * bitOf R a c (nm j)| ≤ 1 := by
      have h2 := R.indicator_nonneg (nm j) (nm i)
      have h3 := R.indicator_le_one (nm j) (nm i)
      rcases bitOf_cases (c := c) a R (nm i) with h4 | h4 <;> rcases bitOf_cases (c := c) a R (nm j) with h5 | h5 <;>
        rw [h4, h5, abs_le] <;> constructor <;> linarith
    rcases penalty_cases ho (hcol i) (nm i) with hi | ⟨hi, hi'⟩ <;> rcases penalty_cases ho (hcol j) (nm j) with hj | ⟨hj, hj'⟩ <;>
      rw [hi, hj]
    · linarith
    · linarith
    · linarith
    · rw [product_eq ho hlt (hcol j) hi' hj', sub_self, abs_zero, add_zero]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [pairTerm, ite_eq_left h]; exact key i j h
  · rw [pairTerm, ite_eq_right (by omega), mul_comm, add_comm]; exact key j i h

omit [Fintype β] [DecidableEq β] in
theorem penalty_nonneg {R : Ranking (Fin n)} (ho : ∀ j < 2 * c, R.above (a j) (a (j + 1))) (hcol : ∀ i, col i < c) (i : β) :
    0 ≤ penalty R a c (col i) (nm i) := by
  rcases penalty_cases ho (hcol i) (nm i) with h | ⟨h, -⟩ <;> rw [h]; exact zero_le_one

variable {R' V : ℝ}

/-- The errors of all products together. -/
theorem abs_compared_sub_le {R : Ranking (Fin n)} (ho : ∀ j < 2 * c, R.above (a j) (a (j + 1))) (hcol : ∀ i, col i < c)
    (hproper : ∀ i j, i ≠ j → (∃ l, e l i ≠ 0 ∧ e l j ≠ 0) → col i ≠ col j)
    (hR : ∀ l, |e₀ l| + ∑ i, |e l i| ≤ R') (hV : ∀ i, ((univ.filter fun l => e l i ≠ 0).card : ℝ) ≤ V) :
    |compared a nm col e₀ e c R - ∑ l, affine e₀ e (fun i => bitOf R a c (nm i)) l ^ 2| ≤
      V * R' ^ 2 * ∑ i, penalty R a c (col i) (nm i) := by
  set D : β → ℝ := fun i => penalty R a c (col i) (nm i)
  have hD : ∀ i, 0 ≤ D i := penalty_nonneg a nm col ho hcol
  have h1 : compared a nm col e₀ e c R - ∑ l, affine e₀ e (fun i => bitOf R a c (nm i)) l ^ 2 =
      ∑ l, ∑ i, ∑ j ∈ univ.erase i, e l i * e l j * (pairTerm a nm col c i j R - bitOf R a c (nm i) * bitOf R a c (nm j)) := by
    simp only [sq_affine e₀ e (fun i => bitOf_sq (c := c) a R (nm i)), compared]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ l, |∑ i, ∑ j ∈ univ.erase i, e l i * e l j * (pairTerm a nm col c i j R - bitOf R a c (nm i) * bitOf R a c (nm j))| ≤
      ∑ i, D i * (2 * (|e l i| * ∑ j ∈ univ.erase i, |e l j|)) := fun l => by
    calc _ ≤ ∑ i, ∑ j ∈ univ.erase i, (|e l i| * |e l j| * D i + |e l i| * |e l j| * D j) := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j hj => ?_))
          have hij : i ≠ j := (ne_of_mem_erase hj).symm
          rw [abs_mul, abs_mul, ← mul_add]
          by_cases h3 : e l i ≠ 0 ∧ e l j ≠ 0
          · exact mul_le_mul_of_nonneg_left (abs_pairTerm_sub_le a nm col ho hcol (hproper i j hij ⟨l, h3⟩)) (by positivity)
          · have h4 : |e l i| * |e l j| = 0 := by
              rw [not_and_or, not_not, not_not] at h3
              rcases h3 with h3 | h3 <;> simp [h3]
            rw [h4, zero_mul, zero_mul]
      _ = _ := by
          have h3 : ∑ i, ∑ j ∈ univ.erase i, |e l i| * |e l j| * D j = ∑ i, ∑ j ∈ univ.erase i, |e l i| * |e l j| * D i := by
            simp only [← Finset.filter_ne', Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i = j
            · simp [h]
            · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]; ring
          simp only [Finset.sum_add_distrib]
          rw [h3, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ l i, 2 * (|e l i| * ∑ j ∈ univ.erase i, |e l j|) ≤ if e l i ≠ 0 then R' ^ 2 else 0 := fun l i => by
    split
    · have h4 := hR l
      rw [← Finset.add_sum_erase _ _ (mem_univ i)] at h4
      have h5 : 0 ≤ ∑ j ∈ univ.erase i, |e l j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h6 := abs_nonneg (e l i)
      have h7 := abs_nonneg (e₀ l)
      have h8 : (|e l i| + ∑ j ∈ univ.erase i, |e l j|) ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (|e l i|), sq_nonneg (∑ j ∈ univ.erase i, |e l j|)]
    · rename_i h; rw [not_not.1 h]; simp
  rw [h1]
  calc _ ≤ ∑ l, ∑ i, D i * (if e l i ≠ 0 then R' ^ 2 else 0) := (abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => (h2 l).trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 l i) (hD i)))
    _ = ∑ i, D i * (((univ.filter fun l => e l i ≠ 0).card : ℝ) * R' ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, D i * (V * R' ^ 2) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hV i) (sq_nonneg _)) (hD i)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The norm of the cost written with comparisons. -/
theorem hasNorm_compared (hac : ∀ i, a c ≠ nm i) (hnm : Function.Injective nm) (hR : ∀ l, |e₀ l| + ∑ i, |e l i| ≤ R') :
    HasNorm (compared a nm col e₀ e c) (Fintype.card Λ * (2 * R' ^ 2)) := by
  have hb : ∀ i, HasNorm (fun R => bitOf R a c (nm i)) 1 := fun i => HasNorm.indicator (hac i)
  have hp : ∀ i j, i ≠ j → HasNorm (pairTerm a nm col c i j) 2 := fun i j hij => by
    unfold pairTerm
    split
    · exact ((hb i).sub (HasNorm.indicator (hnm.ne hij.symm))).mono (by norm_num)
    · exact ((hb j).sub (HasNorm.indicator (hnm.ne hij))).mono (by norm_num)
  have h1 : ∀ l, HasNorm (fun R => e₀ l ^ 2 + ∑ i, (2 * e₀ l * e l i + e l i ^ 2) * bitOf R a c (nm i) +
      ∑ i, ∑ j ∈ univ.erase i, e l i * e l j * pairTerm a nm col c i j R)
      (|e₀ l ^ 2| + ∑ i, |2 * e₀ l * e l i + e l i ^ 2| * 1 + ∑ i, ∑ j ∈ univ.erase i, |e l i * e l j| * 2) := fun l =>
    ((HasNorm.const _).add (HasNorm.sum _ _ _ fun i _ => (hb i).smul _)).add
      (HasNorm.sum _ _ _ fun i _ => HasNorm.sum _ _ _ fun j hj => (hp i j (ne_of_mem_erase hj).symm).smul _)
  refine (HasNorm.sum univ _ _ fun l _ => h1 l).mono ?_
  rw [← nsmul_eq_mul, ← card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l _ => ?_
  set A : ℝ := ∑ i, |e l i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : ∑ i, |2 * e₀ l * e l i + e l i ^ 2| * 1 ≤ 2 * |e₀ l| * A + ∑ i, |e l i| ^ 2 := by
    rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_one]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_two, abs_pow]
  have h3 : ∑ i, ∑ j ∈ univ.erase i, |e l i * e l j| * 2 + 2 * ∑ i, |e l i| ^ 2 = 2 * A ^ 2 := by
    rw [sq A, hA, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase univ (fun j => |e l i| * |e l j|) (mem_univ i), mul_add, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by rw [abs_mul]; ring
  have h4 : 0 ≤ ∑ i, |e l i| ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h5 : (|e₀ l| + A) ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (by positivity) (hR l) 2
  have h6 : |e₀ l ^ 2| = |e₀ l| ^ 2 := abs_pow _ _
  have h7 := mul_nonneg (abs_nonneg (e₀ l)) hA0
  nlinarith [sq_nonneg (|e₀ l|)]

omit [Fintype β] [DecidableEq β] in
theorem hasNorm_penalty (hac : ∀ j ≤ 2 * c, ∀ i, a j ≠ nm i) (hcol : ∀ i, col i < c) (i : β) :
    HasNorm (fun R => penalty R a c (col i) (nm i)) 5 := by
  have h1 : ∀ j ≤ 2 * c, HasNorm (fun R => R.indicator (a j) (nm i)) 1 := fun j hj => HasNorm.indicator (hac j hj i)
  have hc := hcol i
  exact (((HasNorm.const 1).sub ((h1 _ (by omega)).sub (h1 _ (by omega)))).sub ((h1 _ (by omega)).sub (h1 _ (by omega)))).mono
    (by rw [abs_one]; norm_num)

end Score

end ConsistentRankingLawsEveryFixedFractionBelowOne
