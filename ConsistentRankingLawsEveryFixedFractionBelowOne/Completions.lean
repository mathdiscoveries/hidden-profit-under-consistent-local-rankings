/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.BinomialRoot
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset

/-!
# Completions of exposed fair bits

Some fair bits are exposed. The numbers of ones among the other bits of each group are independent binomial variables,
and linear forms of the other bits stay close to their means.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Agree

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The bit vectors with the values `e` on the exposed set `E`. -/
def agree (E : Finset β) (e : β → Bool) : Finset (β → Bool) := univ.filter fun b => ∀ a ∈ E, b a = e a

theorem agree_eq (E : Finset β) (e : β → Bool) :
    agree E e = Fintype.piFinset fun a => if a ∈ E then {e a} else univ := by
  ext b
  simp only [agree, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun a => ?_
  by_cases h : a ∈ E <;> simp [h]

/-- A sum of products over the completions. -/
theorem sum_agree_prod (E : Finset β) (e : β → Bool) (f : β → Bool → ℝ) :
    ∑ b ∈ agree E e, ∏ a, f a (b a) = ∏ a, if a ∈ E then f a (e a) else f a true + f a false := by
  rw [agree_eq, ← Finset.prod_univ_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : a ∈ E <;> simp [h]

theorem card_agree (E : Finset β) (e : β → Bool) : (agree E e).card = 2 ^ Eᶜ.card := by
  rw [agree_eq, Fintype.card_piFinset]
  have h : ∀ a, (if a ∈ E then {e a} else (univ : Finset Bool)).card = if a ∈ E then 1 else 2 := fun a => by
    split <;> simp
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext a; simp

/-- The centered value of a bit. -/
def centered (t : Bool) : ℝ := (if t then 1 else 0) - 1 / 2

/-- An exponential moment of a linear form in the other bits. -/
theorem sum_agree_exp_le (E : Finset β) (e : β → Bool) (c : β → ℝ) (C t : ℝ) (hc : ∀ a, |c a| ≤ C) :
    ∑ b ∈ agree E e, Real.exp (t * ∑ a ∈ Eᶜ, c a * centered (b a)) ≤
      2 ^ Eᶜ.card * Real.exp (Fintype.card β * (t * C) ^ 2 / 8) := by
  have h1 : ∀ b : β → Bool, Real.exp (t * ∑ a ∈ Eᶜ, c a * centered (b a)) =
      ∏ a, (fun a (x : Bool) => if a ∈ E then (1 : ℝ) else Real.exp (t * c a * centered x)) a (b a) := fun b => by
    rw [Finset.mul_sum, Real.exp_sum]
    simp only
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    refine Finset.prod_congr (by ext a; simp) fun a _ => by rw [mul_assoc]
  simp only [h1]
  rw [sum_agree_prod E e fun a x => if a ∈ E then (1 : ℝ) else Real.exp (t * c a * centered x)]
  have h2 : ∀ a, (if a ∈ E then (if a ∈ E then (1 : ℝ) else Real.exp (t * c a * centered (e a))) else
      (if a ∈ E then (1 : ℝ) else Real.exp (t * c a * centered true)) +
        if a ∈ E then (1 : ℝ) else Real.exp (t * c a * centered false)) ≤
      (if a ∈ E then 1 else 2) * Real.exp ((t * C) ^ 2 / 8) := fun a => by
    by_cases h : a ∈ E
    · simp only [h, ite_true, one_mul]
      exact Real.one_le_exp (by positivity)
    · simp only [h, ite_false]
      have h3 : Real.exp (t * c a * centered true) + Real.exp (t * c a * centered false) = 2 * Real.cosh (t * c a / 2) := by
        rw [Real.cosh_eq, centered, centered]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [show t * c a * (1 - 1 / 2) = t * c a / 2 by ring, show t * c a * (0 - 1 / 2) = -(t * c a / 2) by ring]
        ring
      rw [h3]
      refine mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)) two_pos.le
      have h4 : (c a) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
      calc (t * c a / 2) ^ 2 / 2 = t ^ 2 * (c a) ^ 2 / 8 := by ring
        _ ≤ t ^ 2 * C ^ 2 / 8 := by linarith
        _ = _ := by ring
  refine (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => h2 a).trans (le_of_eq ?_)
  · split
    · exact zero_le_one
    · positivity
  · rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, ← Real.exp_nat_mul, Finset.prod_ite, Finset.prod_const_one,
      one_mul, Finset.prod_const]
    congr 2
    · congr 1; ext a; simp
    · ring

/-- **Large deviations** of several linear forms, by a union over signs. -/
theorem card_deviation_le {ι : Type} [Fintype ι] [DecidableEq ι] (E : Finset β) (e : β → Bool) (c : ι → β → ℝ) (C t R : ℝ)
    (hc : ∀ a, ∑ i, |c i a| ≤ C) (ht : 0 ≤ t) :
    (((agree E e).filter fun b => R ≤ ∑ i, |∑ a ∈ Eᶜ, c i a * centered (b a)|).card : ℝ) ≤
      2 ^ Fintype.card ι * Real.exp (Fintype.card β * (t * C) ^ 2 / 8 - t * R) * 2 ^ Eᶜ.card := by
  let sg : Bool → ℝ := fun s => if s then 1 else -1
  have h1 : ∀ b ∈ (agree E e).filter (fun b => R ≤ ∑ i, |∑ a ∈ Eᶜ, c i a * centered (b a)|),
      (1 : ℝ) ≤ ∑ s : ι → Bool, Real.exp (t * ∑ a ∈ Eᶜ, (∑ i, sg (s i) * c i a) * centered (b a)) * Real.exp (-(t * R)) := by
    intro b hb
    have h2 := (mem_filter.1 hb).2
    let s₀ : ι → Bool := fun i => decide (0 ≤ ∑ a ∈ Eᶜ, c i a * centered (b a))
    have h3 : ∑ a ∈ Eᶜ, (∑ i, sg (s₀ i) * c i a) * centered (b a) = ∑ i, |∑ a ∈ Eᶜ, c i a * centered (b a)| := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      by_cases h : 0 ≤ ∑ a ∈ Eᶜ, c i a * centered (b a)
      · simp only [sg, s₀, h, decide_true, ite_true, one_mul, abs_of_nonneg h]
      · simp only [sg, s₀, h, decide_false, Bool.false_eq_true, ite_false, abs_of_neg (not_le.1 h)]; ring
    refine le_trans ?_ (Finset.single_le_sum (f := fun s : ι → Bool =>
      Real.exp (t * ∑ a ∈ Eᶜ, (∑ i, sg (s i) * c i a) * centered (b a)) * Real.exp (-(t * R)))
      (fun _ _ => by positivity) (mem_univ s₀))
    rw [h3, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have := mul_le_mul_of_nonneg_left h2 ht
    linarith
  calc _ = ∑ _b ∈ (agree E e).filter (fun b => R ≤ ∑ i, |∑ a ∈ Eᶜ, c i a * centered (b a)|), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum h1
    _ ≤ ∑ b ∈ agree E e, ∑ s : ι → Bool,
          Real.exp (t * ∑ a ∈ Eᶜ, (∑ i, sg (s i) * c i a) * centered (b a)) * Real.exp (-(t * R)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
    _ = ∑ s : ι → Bool, (∑ b ∈ agree E e, Real.exp (t * ∑ a ∈ Eᶜ, (∑ i, sg (s i) * c i a) * centered (b a))) *
          Real.exp (-(t * R)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _s : ι → Bool, 2 ^ Eᶜ.card * Real.exp (Fintype.card β * (t * C) ^ 2 / 8) * Real.exp (-(t * R)) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
          (sum_agree_exp_le E e _ C t fun a => (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hc a)))
          (Real.exp_pos _).le
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul]
        have : |sg (s i)| = 1 := by simp only [sg]; split <;> simp
        rw [this, one_mul]
    _ = _ := by
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add]
        push_cast; ring

end Agree

/-! ## Counts of ones -/

section Counts

variable {J : Type} [Fintype J] [DecidableEq J] {L Θ : ℕ} [NeZero Θ]

/-- The unexposed bits of a group. -/
def openBits (E : Finset (J × Fin L)) (j : J) : Finset (Fin L) := univ.filter fun l => (j, l) ∉ E

/-- The number of ones among the unexposed bits of a group. -/
def openCount (E : Finset (J × Fin L)) (b : J × Fin L → Bool) (j : J) : ℕ :=
  ((openBits E j).filter fun l => b (j, l) = true).card

omit [Fintype J] in
theorem openCount_le (E : Finset (J × Fin L)) (b : J × Fin L → Bool) (j : J) : openCount E b j ≤ L :=
  (card_filter_le _ _).trans ((card_le_univ _).trans (by rw [Fintype.card_fin]))

theorem card_compl_eq_sum (E : Finset (J × Fin L)) : Eᶜ.card = ∑ j, (openBits E j).card := by
  have h : Eᶜ = univ.filter fun a : J × Fin L => a ∉ E := by ext; simp
  rw [h, card_filter]
  simp only [openBits, card_filter]
  exact Fintype.sum_prod_type' fun j l => if (j, l) ∉ E then 1 else 0

theorem card_agree_counts (E : Finset (J × Fin L)) (e : J × Fin L → Bool) (c : J → ℕ) :
    ((agree E e).filter fun b => openCount E b = c).card = ∏ j, (openBits E j).card.choose (c j) := by
  have h1 : ∏ j, (openBits E j).card.choose (c j) =
      (Fintype.piFinset fun j => powersetCard (c j) (openBits E j)).card := by
    rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun j _ => (card_powersetCard _ _).symm
  rw [h1]
  refine Finset.card_nbij' (fun b j => (openBits E j).filter fun l => b (j, l) = true)
    (fun S a => if a ∈ E then e a else decide (a.2 ∈ S a.1)) (fun b hb => ?_) (fun S hS => ?_) (fun b hb => ?_)
    fun S hS => ?_
  · have h2 := (mem_filter.1 (mem_coe.1 hb)).2
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun j => mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩)
    exact congrFun h2 j
  · have h2 := Fintype.mem_piFinset.1 (mem_coe.1 hS)
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a ha => ite_eq_left ha⟩, funext fun j => ?_⟩)
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (h2 j)
    rw [← h4, openCount]
    congr 1
    ext l
    simp only [openBits, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h5, h6⟩; simpa [h5] using h6
    · intro h5
      have h6 : (j, l) ∉ E := (mem_filter.1 (h3 h5)).2
      exact ⟨h6, by simp [h6, h5]⟩
  · have h2 := (mem_filter.1 (mem_filter.1 (mem_coe.1 hb)).1).2
    funext a
    by_cases ha : a ∈ E
    · simp only [ha, ite_true]; exact (h2 a ha).symm
    · simp [ha, openBits]
  · have h2 := Fintype.mem_piFinset.1 (mem_coe.1 hS)
    funext j
    ext l
    simp only [openBits, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h5, h6⟩; simpa [h5] using h6
    · intro h5
      have h6 : (j, l) ∉ E := (mem_filter.1 ((mem_powersetCard.1 (h2 j)).1 h5)).2
      exact ⟨h6, by simp [h6, h5]⟩

/-- **The counts of the other bits are independent binomial variables.** -/
theorem sum_agree_counts (hL : L < Θ) (E : Finset (J × Fin L)) (e : J × Fin L → Bool) (F : (J → ZMod Θ) → ℝ) :
    ∑ b ∈ agree E e, F (fun j => (openCount E b j : ZMod Θ)) =
      2 ^ Eᶜ.card * ∑ y : J → ZMod Θ, F y * ∏ j, binom (openBits E j).card (y j) := by
  have h1 : ∀ b ∈ agree E e, (fun j => (openCount E b j : ZMod Θ)) ∈ (univ : Finset (J → ZMod Θ)) := fun _ _ => mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : (agree E e).filter (fun b => (fun j => (openCount E b j : ZMod Θ)) = y) =
      (agree E e).filter fun b => openCount E b = fun j => (y j).val := by
    refine filter_congr fun b _ => ?_
    constructor
    · intro h; funext j
      rw [← congrFun h j, ZMod.val_cast_of_lt ((openCount_le E b j).trans_lt hL)]
    · intro h; funext j
      rw [congrFun h j, ZMod.natCast_zmod_val]
  rw [Finset.sum_congr rfl fun b hb => congrArg F (mem_filter.1 hb).2, h2, Finset.sum_const, card_agree_counts,
    nsmul_eq_mul, card_compl_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [binom]
  rw [Finset.prod_div_distrib]
  have h3 : (∏ j, (2 : ℝ) ^ (openBits E j).card) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => by positivity
  push_cast
  field_simp

end Counts

end ConsistentRankingLawsEveryFixedFractionBelowOne
