/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Forms
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Realize

/-!
# The affine forms in the bits

The affine form of a row, written in the bits of the groups and in the binary digits. This file bounds its coefficients, the number of bits that
it uses, and the number of forms that use a given bit.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section BitForms

variable {G q L h : ℕ} {J : Type} [Fintype J] [DecidableEq J] [NeZero q] (π : Fin 24 → Equiv.Perm (Fin G × Fin 6))
  (b : Fin 24 × Fin G → ZMod q) (B T L' : ℕ) (A : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → J → ℕ)

/-- The constant of the form of a row. -/
def bitConst (l : Fin 24 × Fin G) : ℝ :=
  ∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * (-(T : ℝ) - rowHalf A L' i) - B * (b l).val

/-- The coefficients of the form of a row: first for the bits of the groups, then for the digits. -/
def bitCoef (l : Fin 24 × Fin G) : (J × Fin L) ⊕ (((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h) → ℝ :=
  Sum.elim (fun a => ∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * A i a.1) fun p => (rowCoef π (-(q : ℤ)) l p.1 : ℝ) * 2 ^ p.2.1

omit [DecidableEq J] in
omit [NeZero q] in
theorem affine_bits (v : (J × Fin L) ⊕ (((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h) → Bool) (l : Fin 24 × Fin G) :
    affine (bitConst π b B T L' A) (bitCoef (q := q) π A) (bitVal v) l =
      (resid π B b l (wval A T L' (fun a => v (Sum.inl a)) fun i k => v (Sum.inr (i, k))) : ℝ) := by
  have h1 : ∀ i, (rowCount A (fun a => v (Sum.inl a)) i : ℝ) = ∑ a : J × Fin L, (A i a.1 : ℝ) * bitVal v (Sum.inl a) := fun i => by
    rw [rowCount]; push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [bitVal]; split <;> simp
  have h2 : ∀ i, (digitVal (fun k : Fin h => v (Sum.inr (i, k))) : ℝ) = ∑ k : Fin h, 2 ^ k.1 * bitVal v (Sum.inr (i, k)) := fun i => by
    rw [digitVal]; push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [bitVal]; split <;> simp
  have h3 : ∑ a : J × Fin L, (∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * A i a.1) * bitVal v (Sum.inl a) =
      ∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * ∑ a : J × Fin L, (A i a.1 : ℝ) * bitVal v (Sum.inl a) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have h4 : ∑ p : ((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h, (rowCoef π (-(q : ℤ)) l p.1 : ℝ) * 2 ^ p.2.1 * bitVal v (Sum.inr p) =
      ∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * ∑ k : Fin h, 2 ^ k.1 * bitVal v (Sum.inr (i, k)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [affine, Fintype.sum_sum_type]
  simp only [bitCoef, Sum.elim_inl, Sum.elim_inr]
  rw [h3, h4, bitConst, resid]
  simp only [← h1, ← h2, wval]
  push_cast
  rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable {A} {ρ C : ℕ} (hρ : ∀ i, ∑ j, A i j ≤ ρ) (hC : ∀ j, ∑ i, A i j ≤ C)

omit [DecidableEq J] in
theorem sum_bits_row (i : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) : ∑ a : J × Fin L, A i a.1 = L * ∑ j, A i j := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

include hρ

omit [DecidableEq J] in
theorem norm_bits_le (hh : 2 ^ h = 2 * T) (hT : ρ * L' ≤ T) (l : Fin 24 × Fin G) :
    |bitConst π b B T L' A l| + ∑ p, |bitCoef (q := q) (L := L) (h := h) π A l p| ≤ ((6 + q) * (4 * T + ρ * L) + B * q : ℕ) := by
  have hγ : ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| = 6 + q := by exact_mod_cast sum_abs_rowCoef π q l
  have h1 : |bitConst π b B T L' A l| ≤ ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| * (2 * T) + B * q := by
    rw [bitConst]
    refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h2 : rowHalf A L' i ≤ T := by
        rw [rowHalf, ← Finset.sum_mul]; exact (Nat.mul_le_mul_right _ (hρ i)).trans hT
      have h3 : (rowHalf A L' i : ℝ) ≤ T := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (rowHalf A L' i), Nat.cast_nonneg (α := ℝ) T]
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (ZMod.val_lt _).le) (Nat.cast_nonneg _)
  have h2 : ∑ a : J × Fin L, |∑ i, (rowCoef π (-(q : ℤ)) l i : ℝ) * A i a.1| ≤
      ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| * (ρ * L) := by
    calc _ ≤ ∑ a : J × Fin L, ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| * A i a.1 := Finset.sum_le_sum fun a _ =>
          (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (A i a.1))]))
      _ = ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| * ((∑ a : J × Fin L, A i a.1 : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [sum_bits_row, mul_comm]
          exact_mod_cast Nat.mul_le_mul_right L (hρ i)
  have h3 : ∑ p : ((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h, |(rowCoef π (-(q : ℤ)) l p.1 : ℝ) * 2 ^ p.2.1| ≤
      ∑ i, |(rowCoef π (-(q : ℤ)) l i : ℝ)| * (2 * T) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [abs_mul, abs_pow, abs_two]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h4 := digitVal_lt fun _ : Fin h => true
    rw [hh, digitVal] at h4
    simp only [ite_true] at h4
    exact_mod_cast h4.le
  rw [Fintype.sum_sum_type]
  simp only [bitCoef, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_mul, hγ] at h1 h2 h3
  push_cast
  linarith

omit [DecidableEq J] in
omit [NeZero q] in
theorem card_used_le (l : Fin 24 × Fin G) :
    (univ.filter fun p => bitCoef (q := q) (L := L) (h := h) π A l p ≠ 0).card ≤ 7 * (h + ρ * L) := by
  classical
  let I := univ.filter fun i => rowCoef π (-(q : ℤ)) l i ≠ 0
  have hI : I.card ≤ 7 := card_rowCoef_le π _ l
  have h1 : (univ.filter fun p => bitCoef (q := q) (L := L) (h := h) π A l p ≠ 0) ⊆
      (I.biUnion fun i => univ.filter fun a : J × Fin L => A i a.1 ≠ 0).map .inl ∪ (I ×ˢ (univ : Finset (Fin h))).map .inr := by
    intro p hp
    have h2 := (mem_filter.1 hp).2
    rcases p with a | p
    · simp only [bitCoef, Sum.elim_inl] at h2
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      refine mem_union_left _ (mem_map_of_mem _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
      · exact fun h => hi (by rw [h]; simp)
      · exact fun h => hi (by rw [h]; simp)
    · simp only [bitCoef, Sum.elim_inr] at h2
      exact mem_union_right _ (mem_map_of_mem _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => h2 (by rw [h]; simp)⟩, mem_univ _⟩))
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [card_map, card_map, card_product, card_univ, Fintype.card_fin]
  have h2 : ∀ i ∈ I, (univ.filter fun a : J × Fin L => A i a.1 ≠ 0).card ≤ ρ * L := fun i _ => by
    calc _ ≤ ∑ a : J × Fin L, A i a.1 := by
          rw [card_filter]; exact Finset.sum_le_sum fun a _ => by split <;> omega
      _ ≤ ρ * L := by rw [sum_bits_row, mul_comm]; exact Nat.mul_le_mul_right _ (hρ i)
  have h3 := card_biUnion_le_card_mul I _ _ h2
  have h4 := Nat.mul_le_mul_right (ρ * L) hI
  have h5 := Nat.mul_le_mul_right h hI
  linarith

omit hρ in
include hC in
omit [Fintype J] [DecidableEq J] [NeZero q] in
theorem card_forms_le (p) : (univ.filter fun l => bitCoef (q := q) (L := L) (h := h) π A l p ≠ 0).card ≤ 24 * (C + 1) := by
  classical
  rcases p with a | p
  · let I := univ.filter fun i => A i a.1 ≠ 0
    have hI : I.card ≤ C := by
      refine le_trans ?_ (hC a.1)
      rw [card_filter]; exact Finset.sum_le_sum fun a _ => by split <;> omega
    have h1 : (univ.filter fun l => bitCoef (q := q) (L := L) (h := h) π A l (Sum.inl a) ≠ 0) ⊆
        I.biUnion fun i => univ.filter fun l => rowCoef π (-(q : ℤ)) l i ≠ 0 := by
      intro l hl
      have h2 := (mem_filter.1 hl).2
      simp only [bitCoef, Sum.elim_inl] at h2
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      · exact fun h => hi (by rw [h]; simp)
      · exact fun h => hi (by rw [h]; simp)
    have h3 := card_biUnion_le_card_mul I _ 24 fun i _ => card_rows_le π (-(q : ℤ)) i
    have h4 := card_le_card h1
    omega
  · have h1 : (univ.filter fun l => bitCoef (q := q) (L := L) (h := h) π A l (Sum.inr p) ≠ 0) ⊆
        univ.filter fun l => rowCoef π (-(q : ℤ)) l p.1 ≠ 0 := fun l hl => by
      have h2 := (mem_filter.1 hl).2
      simp only [bitCoef, Sum.elim_inr] at h2
      exact mem_filter.2 ⟨mem_univ _, fun h => h2 (by rw [h]; simp)⟩
    exact (card_le_card h1).trans ((card_rows_le π _ _).trans (by omega))

end BitForms

end ConsistentRankingLawsEveryFixedFractionBelowOne
