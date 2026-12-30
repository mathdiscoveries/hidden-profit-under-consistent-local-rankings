/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Finite Fourier sums

The standard character of the integers modulo `m`, its orthogonality in several variables, and the distance of a residue
to zero. These finite sums take the place of the integrals over the torus in the written proof.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Chars

variable {m : ℕ} [NeZero m]

/-- The character `exp (2 π i t / m)`. -/
def ee (t : ZMod m) : ℂ := ZMod.stdAddChar t

theorem ee_zero : ee (0 : ZMod m) = 1 := AddChar.map_zero_eq_one _

theorem ee_add (s t : ZMod m) : ee (s + t) = ee s * ee t := AddChar.map_add_eq_mul _ s t

theorem norm_ee (t : ZMod m) : ‖ee t‖ = 1 := by rw [ee, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem ee_neg (t : ZMod m) : ee (-t) = starRingEnd ℂ (ee t) := by
  have h1 : ee t * ee (-t) = 1 := by rw [← ee_add, add_neg_cancel, ee_zero]
  have h2 : ee t * starRingEnd ℂ (ee t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ee]; norm_num
  have h0 : ee t ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

theorem ee_sum {ι : Type} (s : Finset ι) (f : ι → ZMod m) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ee_add, ih]

theorem sum_ee_mul (b : ZMod m) : ∑ x : ZMod m, ee (x * b) = if b = 0 then (m : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar m)
  rw [ZMod.card] at h
  exact h.trans (by split <;> simp)

/-- The pairing of two vectors. -/
def dotp {ι : Type} [Fintype ι] (v x : ι → ZMod m) : ZMod m := ∑ i, v i * x i

section

variable {ι : Type} [Fintype ι]

omit [NeZero m] in
theorem dotp_add_left (v w x : ι → ZMod m) : dotp (v + w) x = dotp v x + dotp w x := by
  simp [dotp, add_mul, Finset.sum_add_distrib]

omit [NeZero m] in
theorem dotp_neg_left (v x : ι → ZMod m) : dotp (-v) x = -dotp v x := by simp [dotp]

omit [NeZero m] in
theorem dotp_sub_left (v w x : ι → ZMod m) : dotp (v - w) x = dotp v x - dotp w x := by
  rw [sub_eq_add_neg, dotp_add_left, dotp_neg_left, sub_eq_add_neg]

omit [NeZero m] in
theorem dotp_comm (v x : ι → ZMod m) : dotp v x = dotp x v := Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [NeZero m] in
theorem dotp_add_right (v x y : ι → ZMod m) : dotp v (x + y) = dotp v x + dotp v y := by
  rw [dotp_comm, dotp_add_left, dotp_comm x, dotp_comm y]

omit [NeZero m] in
theorem dotp_neg_right (v x : ι → ZMod m) : dotp v (-x) = -dotp v x := by rw [dotp_comm, dotp_neg_left, dotp_comm]

omit [NeZero m] in
theorem dotp_sub_right (v x y : ι → ZMod m) : dotp v (x - y) = dotp v x - dotp v y := by
  rw [dotp_comm, dotp_sub_left, dotp_comm x, dotp_comm y]

/-- **Orthogonality** in several variables. -/
theorem sum_ee_dotp [DecidableEq ι] (x : ι → ZMod m) :
    ∑ v : ι → ZMod m, ee (dotp v x) = if x = 0 then (m : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∑ v : ι → ZMod m, ee (dotp v x) = ∏ i, ∑ c : ZMod m, ee (c * x i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun v _ => ee_sum _ _
  rw [h1]
  simp only [sum_ee_mul]
  split
  · rename_i h; subst h; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

end

/-! ## The distance to zero -/

/-- The distance of a residue to zero. -/
def dist0 (t : ZMod m) : ℕ := t.valMinAbs.natAbs

omit [NeZero m] in
theorem dist0_neg (t : ZMod m) : dist0 (-t) = dist0 t := ZMod.natAbs_valMinAbs_neg t

omit [NeZero m] in
theorem dist0_add_le (s t : ZMod m) : dist0 (s + t) ≤ dist0 s + dist0 t :=
  (ZMod.natAbs_valMinAbs_add_le s t).trans (Int.natAbs_add_le _ _)

omit [NeZero m] in
theorem dist0_sub_le (s t : ZMod m) : dist0 (s - t) ≤ dist0 s + dist0 t := by
  rw [sub_eq_add_neg, ← dist0_neg t]; exact dist0_add_le _ _

omit [NeZero m] in
theorem dist0_natCast_mul_le (k : ℕ) (t : ZMod m) : dist0 ((k : ZMod m) * t) ≤ k * dist0 t := by
  induction k with
  | zero => simp [dist0]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact (dist0_add_le _ _).trans (Nat.add_le_add_right ih _)

theorem two_mul_dist0_le (t : ZMod m) : 2 * dist0 t ≤ m := by
  have := ZMod.natAbs_valMinAbs_le t
  unfold dist0; omega

theorem ee_eq_exp (t : ZMod m) : ee t = Complex.exp (Complex.I * ((2 * Real.pi * t.valMinAbs / m : ℝ) : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := m) t.valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [ee, h]
  congr 1; push_cast; ring

theorem norm_ee_sub_one (t : ZMod m) : ‖ee t - 1‖ = 2 * Real.sin (Real.pi * dist0 t / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [ee_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 1
  have h1 : 2 * Real.pi * (t.valMinAbs : ℝ) / m / 2 = Real.pi * (t.valMinAbs : ℝ) / m := by ring
  have h2 : (dist0 t : ℝ) = |(t.valMinAbs : ℝ)| := by rw [dist0, Nat.cast_natAbs, Int.cast_abs]
  have h3 : 0 ≤ Real.sin (Real.pi * dist0 t / m) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hm]
    have : (2 : ℝ) * dist0 t ≤ m := by exact_mod_cast two_mul_dist0_le t
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) (dist0 t)]
  rw [h1, ← abs_of_nonneg h3, h2]
  rcases abs_choice (t.valMinAbs : ℝ) with h | h <;> rw [h]
  rw [show Real.pi * -(t.valMinAbs : ℝ) / m = -(Real.pi * (t.valMinAbs : ℝ) / m) by ring, Real.sin_neg, abs_neg]

theorem norm_ee_sub_one_le (t : ZMod m) : ‖ee t - 1‖ ≤ 7 * dist0 t / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [norm_ee_sub_one]
  have h1 : Real.sin (Real.pi * dist0 t / m) ≤ Real.pi * dist0 t / m := Real.sin_le (by positivity)
  have h2 : Real.pi * dist0 t / m ≤ 3.5 * dist0 t / m := by
    have := Real.pi_lt_d2
    gcongr; linarith
  calc 2 * Real.sin (Real.pi * dist0 t / m) ≤ 2 * (3.5 * (dist0 t : ℝ) / m) := by linarith
    _ = _ := by ring

theorem le_norm_ee_sub_one (t : ZMod m) : 4 * dist0 t / m ≤ ‖ee t - 1‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [norm_ee_sub_one]
  have h0 : Real.pi * dist0 t / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm two_pos]
    have : (2 : ℝ) * dist0 t ≤ m := by exact_mod_cast two_mul_dist0_le t
    nlinarith [Real.pi_pos]
  have h1 := Real.mul_le_sin (by positivity) h0
  calc _ = 2 * (2 / Real.pi * (Real.pi * dist0 t / m)) := by field_simp; ring
    _ ≤ _ := by linarith

/-- Few residues are close to zero. -/
theorem card_dist0_le (R : ℕ) : (univ.filter fun t : ZMod m => dist0 t ≤ R).card ≤ 2 * R + 1 := by
  have h : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  rw [← h]
  refine Finset.card_le_card_of_injOn (fun t => t.valMinAbs) (fun t ht => ?_) ZMod.injective_valMinAbs.injOn
  have := (mem_filter.1 ht).2
  unfold dist0 at this
  exact mem_coe.2 (mem_Icc.2 (show _ ≤ t.valMinAbs ∧ t.valMinAbs ≤ _ by omega))

/-- For `c > 0`, multiplication by `c` maps at most `c` residues to any given residue. -/
theorem card_mul_eq_le (c : ℕ) (hc : 0 < c) (y : ZMod m) :
    (univ.filter fun t : ZMod m => (c : ZMod m) * t = y).card ≤ c := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  conv_rhs => rw [← card_range c]
  have key : ∀ t : ZMod m, (c : ZMod m) * t = y → c * t.val = m * (c * t.val / m) + y.val := fun t ht => by
    have h1 : ((c * t.val : ℕ) : ZMod m) = y := by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ht]
    have h2 : c * t.val % m = y.val := by rw [← h1, ZMod.val_natCast]
    rw [← h2]; exact (Nat.div_add_mod _ _).symm
  refine Finset.card_le_card_of_injOn (fun t => c * t.val / m) (fun t _ => ?_) fun s hs t ht hst => ?_
  · refine mem_coe.2 (mem_range.2 ((Nat.div_lt_iff_lt_mul hm).2 ?_))
    exact Nat.mul_lt_mul_of_pos_left t.val_lt hc
  · have h1 := key s (mem_filter.1 hs).2
    have h2 := key t (mem_filter.1 ht).2
    simp only at hst
    rw [hst, ← h2] at h1
    exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hc h1)

theorem card_dist0_mul_le (c : ℕ) (hc : 0 < c) (R : ℕ) :
    (univ.filter fun t : ZMod m => dist0 ((c : ZMod m) * t) ≤ R).card ≤ c * (2 * R + 1) := by
  classical
  have h1 : (univ.filter fun t : ZMod m => dist0 ((c : ZMod m) * t) ≤ R) ⊆
      (univ.filter fun y : ZMod m => dist0 y ≤ R).biUnion fun y => univ.filter fun t => (c : ZMod m) * t = y := by
    intro t ht
    exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ c fun y _ => card_mul_eq_le c hc y).trans ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_left c (card_dist0_le R)

end Chars

end ConsistentRankingLawsEveryFixedFractionBelowOne
