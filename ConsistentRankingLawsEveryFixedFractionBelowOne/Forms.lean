/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Expander
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Correction
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Gadget

/-!
# The quadratic cost

The rows of the modular system give affine forms in the integer vector `w`: the sum of the six variables of the row, minus
`q` times the carry of the row, minus `B` times the right side. No integer vector solves too many of the equations. The
vector `w` is an affine function of the bits, so the cost is a sum of squares of affine forms in the bits.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Forms

variable {G q : ℕ} (π : Fin 24 → Equiv.Perm (Fin G × Fin 6))

/-- The coefficients of a row: `1` at its six variables and `t` at its carry. -/
def rowCoef (t : ℤ) (l : Fin 24 × Fin G) : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → ℤ :=
  Sum.elim (fun v => if ((π l.1).symm v).1 = l.2 then 1 else 0) fun l' => if l' = l then t else 0

theorem sum_rowCoef_mul {R : Type} [CommRing R] (t : ℤ) (l : Fin 24 × Fin G) (w : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → R) :
    ∑ i, (rowCoef π t l i : R) * w i = ∑ k, w (Sum.inl (π l.1 (l.2, k))) + t * w (Sum.inr l) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [rowCoef, Sum.elim_inl]
    rw [← Equiv.sum_comp (π l.1), Fintype.sum_prod_type, Finset.sum_eq_single l.2]
    · simp
    · intro g _ hg; simp [hg]
    · exact fun h => absurd (mem_univ _) h
  · simp only [rowCoef, Sum.elim_inr]
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'; simp [hl']
    · exact fun h => absurd (mem_univ _) h

theorem abs_rowCoef (t : ℕ) (l : Fin 24 × Fin G) (i) : |rowCoef π (-t) l i| = rowCoef π t l i := by
  rcases i with v | l' <;> simp only [rowCoef, Sum.elim_inl, Sum.elim_inr] <;> split <;> simp

theorem sum_abs_rowCoef (t : ℕ) (l : Fin 24 × Fin G) : ∑ i, |rowCoef π (-t) l i| = 6 + t := by
  have h := sum_rowCoef_mul π (R := ℤ) t l fun _ => 1
  simp only [mul_one, Int.cast_id] at h
  simp only [abs_rowCoef, h]; simp

theorem card_rowCoef_le (t : ℤ) (l : Fin 24 × Fin G) : (univ.filter fun i => rowCoef π t l i ≠ 0).card ≤ 7 := by
  have h := sum_abs_rowCoef π 1 l
  have h1 : ((univ.filter fun i => rowCoef π t l i ≠ 0).card : ℤ) ≤ ∑ i, |rowCoef π (-(1 : ℕ)) l i| := by
    rw [card_filter]; push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    rcases i with v | l' <;> simp only [rowCoef, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp_all
  have h2 : ((univ.filter fun i => rowCoef π t l i ≠ 0).card : ℤ) ≤ (7 : ℕ) := by rw [h] at h1; simpa using h1
  exact_mod_cast h2

theorem card_rows_le (t : ℤ) (i) : (univ.filter fun l => rowCoef π t l i ≠ 0).card ≤ 24 := by
  rcases i with v | l'
  · have h : (univ.filter fun l => rowCoef π t l (Sum.inl v) ≠ 0) ⊆ univ.image fun p : Fin 24 => (p, ((π p).symm v).1) := by
      intro l hl
      have h1 := (mem_filter.1 hl).2
      simp only [rowCoef, Sum.elim_inl, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1
      exact mem_image.2 ⟨l.1, mem_univ _, Prod.ext rfl h1⟩
    exact (card_le_card h).trans (card_image_le.trans (by simp))
  · have h : (univ.filter fun l => rowCoef π t l (Sum.inr l') ≠ 0) ⊆ {l'} := by
      intro l hl
      have h1 := (mem_filter.1 hl).2
      simp only [rowCoef, Sum.elim_inr, ne_eq, ite_eq_right_iff, not_forall] at h1
      obtain ⟨h1, -⟩ := h1
      exact mem_singleton.2 h1.symm
    exact (card_le_card h).trans (by simp)

variable [NeZero q]

/-- The combination of rows, as an additive map. -/
def rowMap : (Fin 24 × Fin G → ZMod q) →+ (Fin G × Fin 6 → ZMod q) where
  toFun := transposeRows π
  map_zero' := by funext v; simp [transposeRows]
  map_add' x y := by funext v; simp [transposeRows, Finset.sum_add_distrib]

/-- The left side of a row of the modular system. -/
def rowSum (x : Fin G × Fin 6 → ZMod q) (l : Fin 24 × Fin G) : ZMod q := ∑ k, x (π l.1 (l.2, k))

omit [NeZero q] in
theorem dotp_rowMap_single (x : Fin G × Fin 6 → ZMod q) (l : Fin 24 × Fin G) :
    dotp (rowMap π (Pi.single l 1)) x = rowSum π x l := by
  have h1 : ∀ v, rowMap π (Pi.single l (1 : ZMod q)) v = (rowCoef π 0 l (Sum.inl v) : ZMod q) := fun v => by
    change ∑ p, (Pi.single l (1 : ZMod q) : Fin 24 × Fin G → ZMod q) (p, ((π p).symm v).1) = _
    rw [Finset.sum_eq_single l.1]
    · simp only [Pi.single_apply, rowCoef, Sum.elim_inl]
      have : (l.1, ((π l.1).symm v).1) = l ↔ ((π l.1).symm v).1 = l.2 := by rw [Prod.ext_iff]; simp
      simp [this]
    · intro p _ hp
      exact Pi.single_eq_of_ne (fun h => hp (congrArg Prod.fst h)) _
    · exact fun h => absurd (mem_univ _) h
  have h2 := sum_rowCoef_mul π (0 : ℤ) l (Sum.elim x fun _ => (0 : ZMod q))
  rw [Fintype.sum_sum_type] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero] at h2
  simp only [dotp, h1]
  exact h2

/-- The representatives of the variables and the carries of the rows. -/
def reps (i : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) (x : Fin G × Fin 6 → ZMod q) : ℕ :=
  Sum.elim (fun v => (x v).val) (fun l => (∑ k, (x (π l.1 (l.2, k))).val) / q) i

/-- The variables that a coordinate of `reps` uses. -/
def repsDep (i : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) : Finset (Fin G × Fin 6) :=
  Sum.elim (fun v => {v}) (groupSet π) i

omit [NeZero q] in
theorem card_repsDep_le (i) : (repsDep π i).card ≤ 6 := by
  rcases i with v | l
  · simp [repsDep]
  · exact card_image_le.trans (by simp)

omit [NeZero q] in
theorem reps_congr (i) (x y : Fin G × Fin 6 → ZMod q) (h : ∀ v ∈ repsDep π i, x v = y v) : reps π i x = reps π i y := by
  rcases i with v | l
  · simp only [reps, Sum.elim_inl]; rw [h v (mem_singleton_self v)]
  · simp only [reps, Sum.elim_inr]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [h _ (mem_image.2 ⟨k, mem_univ _, rfl⟩)]

theorem reps_le (hq : 6 ≤ q) (i) (x : Fin G × Fin 6 → ZMod q) : reps π i x ≤ q := by
  rcases i with v | l
  · exact (ZMod.val_lt (x v)).le
  · simp only [reps, Sum.elim_inr]
    refine Nat.div_le_of_le_mul ?_
    calc ∑ k, (x (π l.1 (l.2, k))).val ≤ ∑ _k : Fin 6, q := Finset.sum_le_sum fun k _ => (ZMod.val_lt _).le
      _ = 6 * q := by simp
      _ ≤ q * q := Nat.mul_le_mul_right _ hq

/-- The affine form of a row in the integer vector `w`. -/
def resid (B : ℕ) (b : Fin 24 × Fin G → ZMod q) (l : Fin 24 × Fin G) (w : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → ℤ) : ℤ :=
  ∑ i, rowCoef π (-(q : ℤ)) l i * w i - B * (b l).val

/-- At the integer vector that belongs to `x`, the form is a multiple of the difference of the two sides. -/
theorem resid_reps (B : ℕ) (b : Fin 24 × Fin G → ZMod q) (l : Fin 24 × Fin G) (x : Fin G × Fin 6 → ZMod q) :
    resid π B b l (fun i => (B * reps π i x : ℕ)) = B * (((rowSum π x l).val : ℤ) - (b l).val) := by
  have h1 := sum_rowCoef_mul π (R := ℤ) (-(q : ℤ)) l fun i => ((B * reps π i x : ℕ) : ℤ)
  simp only [Int.cast_id] at h1
  rw [resid, h1]
  have h2 : (rowSum π x l).val = (∑ k, (x (π l.1 (l.2, k))).val) % q := by
    rw [← ZMod.val_natCast]
    congr 1
    push_cast
    exact Finset.sum_congr rfl fun k _ => (ZMod.natCast_zmod_val _).symm
  have h3 := Nat.mod_add_div (∑ k, (x (π l.1 (l.2, k))).val) q
  rw [h2]
  have h4 : ((∑ k, (x (π l.1 (l.2, k))).val : ℕ) : ℤ) = ((∑ k, (x (π l.1 (l.2, k))).val) % q : ℕ) +
      q * ((∑ k, (x (π l.1 (l.2, k))).val) / q : ℕ) := by exact_mod_cast h3.symm
  have h5 : ∑ k, ((B * reps π (Sum.inl (π l.1 (l.2, k))) x : ℕ) : ℤ) = B * ((∑ k, (x (π l.1 (l.2, k))).val : ℕ) : ℤ) := by
    push_cast; rw [Finset.mul_sum]; rfl
  have h6 : ((B * reps π (Sum.inr l) x : ℕ) : ℤ) = B * ((∑ k, (x (π l.1 (l.2, k))).val) / q : ℕ) := by
    rw [Nat.cast_mul]; rfl
  rw [h5, h6, h4]; ring

/-- **No integer vector is cheap.** -/
theorem le_sum_resid_sq (hq : q.Prime) {B : ℕ} (hB : B.Coprime q) (b : Fin 24 × Fin G → ZMod q)
    (hb : ∀ x, 6 * G ≤ (univ.filter fun l => rowSum π x l ≠ b l).card) (w : (Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → ℤ) :
    ((6 * G : ℕ) : ℤ) ≤ ∑ l, resid π B b l w ^ 2 := by
  have := Fact.mk hq
  have hB' : (B : ZMod q) ≠ 0 := fun h => by
    have h1 := (ZMod.natCast_eq_zero_iff B q).1 h
    have h2 := Nat.Coprime.eq_one_of_dvd hB.symm h1
    exact hq.one_lt.ne' h2
  let x : Fin G × Fin 6 → ZMod q := fun v => (B : ZMod q)⁻¹ * (w (Sum.inl v) : ZMod q)
  have h1 : ∀ l, rowSum π x l ≠ b l → 1 ≤ resid π B b l w ^ 2 := fun l hl => by
    have h2 : resid π B b l w ≠ 0 := fun h => by
      have h3 := congrArg (Int.cast : ℤ → ZMod q) h
      have h4 := sum_rowCoef_mul π (R := ZMod q) (-(q : ℤ)) l fun i => (w i : ZMod q)
      simp only [resid] at h3
      push_cast at h3 h4
      rw [h4, ZMod.natCast_zmod_val, ZMod.natCast_self, neg_zero, zero_mul, add_zero, sub_eq_zero] at h3
      refine hl ?_
      simp only [rowSum, x]
      rw [← Finset.mul_sum, h3, ← mul_assoc, inv_mul_cancel₀ hB', one_mul]
    have h3 : 0 < resid π B b l w ^ 2 := by positivity
    omega
  calc ((6 * G : ℕ) : ℤ) ≤ ((univ.filter fun l => rowSum π x l ≠ b l).card : ℤ) := by exact_mod_cast hb x
    _ = ∑ l, if rowSum π x l ≠ b l then 1 else 0 := by rw [card_filter]; push_cast; rfl
    _ ≤ _ := Finset.sum_le_sum fun l _ => by
        split
        · rename_i h; exact h1 l h
        · positivity

/-- **The cost has mean zero under the signed law.** -/
theorem sum_sigma_mul_resid {r : ℕ} (hr : 1 ≤ r)
    (hΦ : ∀ l : Fin 24 × Fin G → ZMod q, l ≠ 0 → wt l ≤ 2 * r → 2 * wt l < wt (rowMap π l)) (B : ℕ)
    (b : Fin 24 × Fin G → ZMod q) :
    ∑ x, sigma (rowMap π) b r x * ∑ l, (resid π B b l (fun i => (B * reps π i x : ℕ)) : ℝ) ^ 2 = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h1 : ∀ c : ZMod q, wt (c • (Pi.single l 1 : Fin 24 × Fin G → ZMod q)) ≤ r := fun c => by
    refine le_trans (card_le_one.2 fun i hi j hj => ?_) hr
    have h2 : ∀ i, (c • (Pi.single l 1 : Fin 24 × Fin G → ZMod q)) i ≠ 0 → i = l := fun i hi => by
      by_contra h
      exact hi (by rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero])
    rw [h2 i (mem_filter.1 hi).2, h2 j (mem_filter.1 hj).2]
  have h2 := sum_sigma_mul_row (rowMap π) b r hΦ h1 fun t => ((B : ℝ) * ((t.val : ℝ) - (b l).val)) ^ 2
  rw [show dotp (Pi.single l (1 : ZMod q)) b = b l by simp [dotp, Pi.single_apply]] at h2
  simp only [dotp_rowMap_single, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [resid_reps]; push_cast; rfl

end Forms

end ConsistentRankingLawsEveryFixedFractionBelowOne
