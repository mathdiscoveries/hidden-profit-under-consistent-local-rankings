/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.ExposureBound
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Completions

/-!
# One correction for all exposures

A law on fair bits `b` and binary digits `d`: the bits are uniform, the variables `x` follow the signed law `σ`, and the digits
encode the vector `t = B z(x) - A Y`, where `Y` counts the ones of each group minus half the group size. A small
nonnegative measure is added once. After that, all masses are nonnegative that remain when a large fraction of the
bits is exposed.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Binary digits -/

/-- The number with the given binary digits. -/
def digitVal {h : ℕ} (d : Fin h → Bool) : ℕ := ∑ k, if d k then 2 ^ k.1 else 0

theorem digitVal_succ {h : ℕ} (d : Fin (h + 1) → Bool) :
    digitVal d = (if d 0 then 1 else 0) + 2 * digitVal fun k => d k.succ := by
  rw [digitVal, Fin.sum_univ_succ, digitVal, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.val_succ, pow_succ]; split <;> ring

theorem digitVal_lt : ∀ {h : ℕ} (d : Fin h → Bool), digitVal d < 2 ^ h
  | 0, d => by simp [digitVal]
  | h + 1, d => by
    rw [digitVal_succ, pow_succ]
    have := digitVal_lt fun k => d k.succ
    split <;> omega

theorem digitVal_injective : ∀ {h : ℕ}, Function.Injective (digitVal (h := h))
  | 0 => fun d d' _ => Subsingleton.elim d d'
  | h + 1 => fun d d' hd => by
    rw [digitVal_succ, digitVal_succ] at hd
    have h1 : d 0 = d' 0 := by
      cases h2 : d 0 <;> cases h3 : d' 0 <;> simp only [h2, h3, Bool.false_eq_true, ite_true, ite_false] at hd ⊢ <;> omega
    have h2 : digitVal (fun k => d k.succ) = digitVal fun k => d' k.succ := by rw [h1] at hd; omega
    have h3 := digitVal_injective h2
    funext k
    refine Fin.cases h1 (fun k => congrFun h3 k) k

/-- The digits give every residue exactly once. -/
theorem digitVal_bijective {h Θ : ℕ} [NeZero Θ] (hΘ : 2 ^ h = Θ) :
    Function.Bijective fun d : Fin h → Bool => (digitVal d : ZMod Θ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro d d' hd
    have h1 := congrArg ZMod.val hd
    simp only at h1
    rw [ZMod.val_cast_of_lt (hΘ ▸ digitVal_lt d), ZMod.val_cast_of_lt (hΘ ▸ digitVal_lt d')] at h1
    exact digitVal_injective h1
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card, hΘ]

/-- A sum of a geometric weight along an interval of integers. -/
theorem sum_pow_natAbs_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) (v : ℤ) :
    ∑ t ∈ range n, ρ ^ ((t : ℤ) + v).natAbs ≤ 2 / (1 - ρ) := by
  have hgeom : ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f s → ∑ t ∈ s, ρ ^ f t ≤ 1 / (1 - ρ) := fun s f hf => by
    rw [← Finset.sum_image (g := f) (f := fun i => ρ ^ i) hf, one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (range n) fun t => 0 ≤ (t : ℤ) + v]
  have h2 := hgeom ((range n).filter fun t => 0 ≤ (t : ℤ) + v) (fun t => ((t : ℤ) + v).natAbs) fun a ha b hb hab => by
    have := (mem_filter.1 (mem_coe.1 ha)).2; have := (mem_filter.1 (mem_coe.1 hb)).2; simp only at hab; omega
  have h3 := hgeom ((range n).filter fun t => ¬ 0 ≤ (t : ℤ) + v) (fun t => ((t : ℤ) + v).natAbs) fun a ha b hb hab => by
    have := (mem_filter.1 (mem_coe.1 ha)).2; have := (mem_filter.1 (mem_coe.1 hb)).2; simp only at hab; omega
  calc _ ≤ 1 / (1 - ρ) + 1 / (1 - ρ) := add_le_add h2 h3
    _ = _ := by ring

/-! ## The law -/

section Law

variable {q Θ : ℕ} [NeZero q] [NeZero Θ] {V ι J : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] {L h : ℕ}

/-- The weighted number of ones in row `i`. -/
def rowCount (A : ι → J → ℕ) (b : J × Fin L → Bool) (i : ι) : ℕ := ∑ a, if b a then A i a.1 else 0

/-- Half of the row sum of `A`, times the group size `2 L'`. -/
def rowHalf (A : ι → J → ℕ) (L' : ℕ) (i : ι) : ℕ := ∑ j, A i j * L'

/-- The integer vector `w = t + A Y` that is read off the bits and the digits. -/
def wval (A : ι → J → ℕ) (T L' : ℕ) (b : J × Fin L → Bool) (d : ι → Fin h → Bool) (i : ι) : ℤ :=
  (digitVal (d i) : ℤ) - T + ((rowCount A b i : ℤ) - rowHalf A L' i)

/-- The signed law before the correction. -/
def nuLaw (σ : (V → ZMod q) → ℝ) (z : ι → (V → ZMod q) → ℕ) (A : ι → J → ℕ) (B T L' : ℕ) (b : J × Fin L → Bool)
    (d : ι → Fin h → Bool) : ℝ :=
  (2 ^ Fintype.card (J × Fin L))⁻¹ * ∑ x, σ x * if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then 1 else 0

/-- The nonnegative correction. -/
def kapLaw (A : ι → J → ℕ) (T L' : ℕ) (c₁ c₂ ρ : ℝ) (b : J × Fin L → Bool) (d : ι → Fin h → Bool) : ℝ :=
  (2 ^ Fintype.card (J × Fin L))⁻¹ * (c₁ + c₂ * ρ ^ ∑ i, (wval A T L' b d i).natAbs)

variable (σ : (V → ZMod q) → ℝ) (z : ι → (V → ZMod q) → ℕ) (A : ι → J → ℕ) {B T L' : ℕ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem rowCount_le (hL : L = 2 * L') (b : J × Fin L → Bool) (i : ι) : rowCount A b i ≤ 2 * rowHalf A L' i := by
  calc rowCount A b i ≤ ∑ a : J × Fin L, A i a.1 := Finset.sum_le_sum fun a _ => by split <;> omega
    _ = ∑ j, A i j * L := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    _ = _ := by rw [rowHalf, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hL]; ring

omit [NeZero q] [NeZero Θ] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [DecidableEq J] in
/-- The equation between integers is the equation modulo `Θ`, since both sides stay in one period. -/
theorem wval_eq_iff (hΘ : Θ = 2 * T) (hh : 2 ^ h = Θ) (hL : L = 2 * L') (hrange : ∀ i, B * q + rowHalf A L' i < T)
    (hz : ∀ i x, z i x ≤ q) (b : J × Fin L → Bool) (d : ι → Fin h → Bool) (x : V → ZMod q) (i : ι) :
    wval A T L' b d i = (B * z i x : ℕ) ↔ (digitVal (d i) : ZMod Θ) =
      ((T + B * z i x + rowHalf A L' i : ℕ) : ZMod Θ) - (rowCount A b i : ZMod Θ) := by
  have h1 := digitVal_lt (d i)
  have h2 := rowCount_le A hL b i
  have h3 := hrange i
  have h4 : B * z i x ≤ B * q := Nat.mul_le_mul_left _ (hz i x)
  have h5 : ((T + B * z i x + rowHalf A L' i : ℕ) : ZMod Θ) - (rowCount A b i : ZMod Θ) =
      ((T + B * z i x + rowHalf A L' i - rowCount A b i : ℕ) : ZMod Θ) := by
    rw [Nat.cast_sub (by omega)]
  rw [h5, wval]
  constructor
  · intro h6
    congr 1
    omega
  · intro h6
    have h7 := congrArg ZMod.val h6
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h7
    omega

omit [NeZero q] [Fintype V] [DecidableEq V] [DecidableEq J] in
/-- For given bits and variables exactly one digit vector fits, so sums over digits collapse. -/
theorem sum_digits_eq (hΘ : Θ = 2 * T) (hh : 2 ^ h = Θ) (hL : L = 2 * L')
    (hrange : ∀ i, B * q + rowHalf A L' i < T) (hz : ∀ i x, z i x ≤ q) (b : J × Fin L → Bool) (x : V → ZMod q)
    (φ : (ι → ℤ) → ℝ) :
    ∑ d : ι → Fin h → Bool, (if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then 1 else 0) * φ (wval A T L' b d) =
      φ fun i => (B * z i x : ℕ) := by
  classical
  have h1 : ∀ i, ∃ d : Fin h → Bool, (digitVal d : ZMod Θ) =
      ((T + B * z i x + rowHalf A L' i : ℕ) : ZMod Θ) - (rowCount A b i : ZMod Θ) := fun i =>
    (digitVal_bijective hh).2 _
  choose d₀ hd₀ using h1
  have h2 : ∀ i, wval A T L' b d₀ i = (B * z i x : ℕ) := fun i =>
    (wval_eq_iff z A hΘ hh hL hrange hz b d₀ x i).2 (hd₀ i)
  rw [Finset.sum_eq_single d₀]
  · rw [ite_eq_left h2, one_mul, funext h2]
  · intro d _ hd
    rw [ite_eq_right, zero_mul]
    intro h3
    refine hd (funext fun i => (digitVal_bijective hh).1 ?_)
    exact ((wval_eq_iff z A hΘ hh hL hrange hz b d x i).1 (h3 i)).trans (hd₀ i).symm
  · exact fun h3 => absurd (mem_univ _) h3

/-- **Means under the signed law**: the vector `w` is always `B z(x)`. -/
theorem sum_nuLaw_mul (hΘ : Θ = 2 * T) (hh : 2 ^ h = Θ) (hL : L = 2 * L')
    (hrange : ∀ i, B * q + rowHalf A L' i < T) (hz : ∀ i x, z i x ≤ q) (φ : (ι → ℤ) → ℝ) :
    ∑ b : J × Fin L → Bool, ∑ d : ι → Fin h → Bool, nuLaw σ z A B T L' b d * φ (wval A T L' b d) =
      ∑ x, σ x * φ fun i => (B * z i x : ℕ) := by
  have h1 : ∀ b : J × Fin L → Bool, ∑ d : ι → Fin h → Bool, nuLaw σ z A B T L' b d * φ (wval A T L' b d) =
      (2 ^ Fintype.card (J × Fin L))⁻¹ * ∑ x, σ x * φ fun i => (B * z i x : ℕ) := fun b => by
    simp only [nuLaw, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, sum_digits_eq z A hΘ hh hL hrange hz b x φ]
  simp only [h1]
  rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

omit [DecidableEq ι] [DecidableEq J] in
theorem kapLaw_nonneg {c₁ c₂ ρ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ ρ) (b : J × Fin L → Bool)
    (d : ι → Fin h → Bool) : 0 ≤ kapLaw A T L' c₁ c₂ ρ b d := by unfold kapLaw; positivity

omit [NeZero Θ] in
/-- **The correction is small.** -/
theorem sum_kapLaw_le (hh : 2 ^ h = Θ) {c₁ c₂ ρ : ℝ} (h2 : 0 ≤ c₂) (h3 : 0 ≤ ρ) (h4 : ρ < 1) :
    ∑ b : J × Fin L → Bool, ∑ d : ι → Fin h → Bool, kapLaw A T L' c₁ c₂ ρ b d ≤
      c₁ * (Θ : ℝ) ^ Fintype.card ι + c₂ * (2 / (1 - ρ)) ^ Fintype.card ι := by
  have h5 : ∀ b : J × Fin L → Bool, ∑ d : ι → Fin h → Bool, ρ ^ ∑ i, (wval A T L' b d i).natAbs ≤
      (2 / (1 - ρ)) ^ Fintype.card ι := fun b => by
    let v : ι → ℤ := fun i => (rowCount A b i : ℤ) - rowHalf A L' i - T
    have h6 : ∀ d : ι → Fin h → Bool, ρ ^ ∑ i, (wval A T L' b d i).natAbs =
        ∏ i, ρ ^ ((digitVal (d i) : ℤ) + v i).natAbs := fun d => by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [wval, v]; congr 1; ring
    simp only [h6]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => (univ : Finset (Fin h → Bool)))
      fun i d => ρ ^ ((digitVal d : ℤ) + v i).natAbs, ← card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => ?_
    refine le_trans (le_of_eq ?_) (sum_pow_natAbs_le ρ h3 h4 Θ (v i))
    rw [← Finset.sum_image (g := digitVal) (f := fun t : ℕ => ρ ^ ((t : ℤ) + v i).natAbs)
      fun a _ b _ hab => digitVal_injective hab]
    congr 1
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨d, -, rfl⟩ := mem_image.1 ht
      exact mem_range.2 (hh ▸ digitVal_lt d)
    · rw [card_range, card_image_of_injective _ digitVal_injective, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, hh]
  have h6 : ∀ b : J × Fin L → Bool, ∑ d : ι → Fin h → Bool, kapLaw A T L' c₁ c₂ ρ b d ≤
      (2 ^ Fintype.card (J × Fin L))⁻¹ * (c₁ * (Θ : ℝ) ^ Fintype.card ι + c₂ * (2 / (1 - ρ)) ^ Fintype.card ι) := fun b => by
    simp only [kapLaw]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hh, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (h5 b) h2
    linarith
  refine (Finset.sum_le_sum fun b _ => h6 b).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The weighted number of ones, split into exposed and other bits. -/
theorem rowCount_agree {E : Finset (J × Fin L)} {e b : J × Fin L → Bool} (hb : b ∈ agree E e) (i : ι) :
    (rowCount A b i : ℝ) = (∑ a ∈ E, if e a then (A i a.1 : ℝ) else 0) + (∑ a ∈ Eᶜ, (A i a.1 : ℝ) / 2) +
      ∑ a ∈ Eᶜ, (A i a.1 : ℝ) * centered (b a) := by
  have h1 := (mem_filter.1 hb).2
  rw [rowCount]
  push_cast
  rw [← Finset.sum_add_sum_compl E, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by rw [h1 a ha]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [centered]; split <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- The weighted number of ones, split into the part of the exposed bits and the weighted counts of ones among the other
bits of each group. -/
theorem rowCount_open {E : Finset (J × Fin L)} {e b : J × Fin L → Bool} (hb : b ∈ agree E e) (i : ι) :
    rowCount A b i = (∑ a ∈ E, if e a then A i a.1 else 0) + ∑ j, A i j * openCount E b j := by
  have h1 := (mem_filter.1 hb).2
  rw [rowCount, ← Finset.sum_add_sum_compl E]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by rw [h1 a ha]
  · have h2 : Eᶜ = univ.filter fun a : J × Fin L => a ∉ E := by ext; simp
    rw [h2, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [openCount, openBits, card_filter, Finset.filter_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h3 : (j, l) ∈ E <;> by_cases h4 : b (j, l) = true <;> simp [h3, h4]

/-- **All masses after an exposure are nonnegative.** The hypothesis `hmass` is the lower bound for the signed mass of one
value. If the mean of `w` is close to zero, the second part of the correction is large enough. Otherwise the signed law
needs a large deviation, and the first part is large enough. -/
theorem completion_nonneg (hΘ : Θ = 2 * T) (hh : 2 ^ h = Θ) (hL : L = 2 * L') (hLΘ : L < Θ)
    (hrange : ∀ i, B * q + rowHalf A L' i < T) (hz : ∀ i x, z i x ≤ q) {Q E₁ c₁ c₂ ρ tl t : ℝ} {R C : ℕ}
    (hσ1 : ∑ x, |σ x| ≤ Q) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : ∀ j, ∑ i, A i j ≤ C)
    (ht : 0 ≤ t) (htl : 2 ^ Fintype.card ι * Real.exp (Fintype.card (J × Fin L) * (t * C) ^ 2 / 8 - t * R) ≤ tl)
    (htl2 : tl ≤ 1 / 2) (hnear : E₁ ≤ c₂ * ρ ^ (3 * R) / 2) (hfar : Q * tl ≤ c₁) (hR : Fintype.card ι * (B * q) ≤ R)
    (E : Finset (J × Fin L))
    (hmass : ∀ κ₀ : ι → ZMod Θ, -E₁ ≤ ∑ x, σ x * ∑ y : J → ZMod Θ,
      if mulA A y = (fun i => (B : ZMod Θ) * (z i x : ZMod Θ) + κ₀ i) then ∏ j, binom (openBits E j).card (y j) else 0)
    (e : J × Fin L → Bool) (d : ι → Fin h → Bool) :
    0 ≤ ∑ b ∈ agree E e, (nuLaw σ z A B T L' b d + kapLaw A T L' c₁ c₂ ρ b d) := by
  classical
  have hQ : 0 ≤ Q := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hσ1
  set Z : ℝ := 2 ^ Eᶜ.card
  have hZ : 0 < Z := by positivity
  set N : ℝ := 2 ^ Fintype.card (J × Fin L)
  have hN : 0 < N := by positivity
  -- the deviation of the row counts and the conditional mean of `w`
  let D : (J × Fin L → Bool) → ι → ℝ := fun b i => ∑ a ∈ Eᶜ, (A i a.1 : ℝ) * centered (b a)
  let u : ι → ℝ := fun i => (digitVal (d i) : ℝ) - T +
    ((∑ a ∈ E, if e a then (A i a.1 : ℝ) else 0) + (∑ a ∈ Eᶜ, (A i a.1 : ℝ) / 2) - rowHalf A L' i)
  have hw : ∀ b ∈ agree E e, ∀ i, (wval A T L' b d i : ℝ) = u i + D b i := fun b hb i => by
    simp only [wval, u, D]
    push_cast
    rw [rowCount_agree A hb i]; ring
  let dev : Finset (J × Fin L → Bool) := (agree E e).filter fun b => (R : ℝ) ≤ ∑ i, |D b i|
  have hdev : (dev.card : ℝ) ≤ tl * Z := by
    refine (card_deviation_le E e (fun i a => (A i a.1 : ℝ)) C t R (fun a => ?_) ht).trans
      (mul_le_mul_of_nonneg_right htl hZ.le)
    have : ∑ i, |(A i a.1 : ℝ)| = ((∑ i, A i a.1 : ℕ) : ℝ) := by
      push_cast; exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
    rw [this]; exact_mod_cast hC a.1
  have hcard : ((agree E e).card : ℝ) = Z := by rw [card_agree]; push_cast; rfl
  -- the signed part
  let sg : ℝ := ∑ b ∈ agree E e, ∑ x, σ x * if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then 1 else 0
  have hsplit : ∑ b ∈ agree E e, (nuLaw σ z A B T L' b d + kapLaw A T L' c₁ c₂ ρ b d) =
      N⁻¹ * (sg + (Z * c₁ + c₂ * ∑ b ∈ agree E e, ρ ^ ∑ i, (wval A T L' b d i).natAbs)) := by
    simp only [nuLaw, kapLaw, Finset.sum_add_distrib, ← Finset.mul_sum, sg]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  rw [hsplit]
  refine mul_nonneg (inv_nonneg.2 hN.le) ?_
  have hρsum : 0 ≤ ∑ b ∈ agree E e, ρ ^ ∑ i, (wval A T L' b d i).natAbs := Finset.sum_nonneg fun _ _ => by positivity
  rcases le_or_gt (∑ i, |u i|) (2 * R) with hu | hu
  · -- near the center
    have h1 : -(Z * E₁) ≤ sg := by
      let κ₀ : ι → ZMod Θ := fun i => ((T + rowHalf A L' i : ℕ) : ZMod Θ) - (digitVal (d i) : ZMod Θ) -
        ((∑ a ∈ E, if e a then A i a.1 else 0 : ℕ) : ZMod Θ)
      let F : (J → ZMod Θ) → ℝ := fun y => ∑ x, σ x *
        if mulA A y = (fun i => (B : ZMod Θ) * (z i x : ZMod Θ) + κ₀ i) then 1 else 0
      have h2 : ∀ b ∈ agree E e, (∑ x, σ x * if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then 1 else 0) =
          F fun j => (openCount E b j : ZMod Θ) := fun b hb => by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        refine if_congr ?_ rfl rfl
        rw [funext_iff]
        refine forall_congr' fun i => ?_
        rw [wval_eq_iff z A hΘ hh hL hrange hz b d x i, rowCount_open A hb i]
        simp only [mulA, κ₀]
        push_cast
        constructor
        · intro h3; rw [h3]; ring
        · intro h3; linear_combination h3
      have h3 : sg = Z * ∑ x, σ x * ∑ y : J → ZMod Θ, if mulA A y = (fun i => (B : ZMod Θ) * (z i x : ZMod Θ) + κ₀ i)
          then ∏ j, binom (openBits E j).card (y j) else 0 := by
        simp only [sg]
        rw [Finset.sum_congr rfl h2, sum_agree_counts hLΘ E e F]
        congr 1
        simp only [F, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split <;> ring
      rw [h3]
      have := mul_le_mul_of_nonneg_left (hmass κ₀) hZ.le
      linarith
    have h2 : Z / 2 * ρ ^ (3 * R) ≤ ∑ b ∈ agree E e, ρ ^ ∑ i, (wval A T L' b d i).natAbs := by
      let good := (agree E e).filter fun b => ¬ (R : ℝ) ≤ ∑ i, |D b i|
      have h3 : Z / 2 ≤ (good.card : ℝ) := by
        have h4 := Finset.card_filter_add_card_filter_not (s := agree E e) fun b => (R : ℝ) ≤ ∑ i, |D b i|
        have h5 : (dev.card : ℝ) + good.card = Z := by rw [← hcard]; exact_mod_cast h4
        have h6 := mul_le_mul_of_nonneg_right htl2 hZ.le
        linarith
      calc Z / 2 * ρ ^ (3 * R) ≤ good.card * ρ ^ (3 * R) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ∑ _b ∈ good, ρ ^ (3 * R) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ good, ρ ^ ∑ i, (wval A T L' b d i).natAbs := by
            refine Finset.sum_le_sum fun b hb => pow_le_pow_of_le_one hρ0 hρ1 ?_
            obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
            have h4 : ((∑ i, (wval A T L' b d i).natAbs : ℕ) : ℝ) ≤ ∑ i, |u i| + ∑ i, |D b i| := by
              rw [← Finset.sum_add_distrib]; push_cast
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Nat.cast_natAbs, Int.cast_abs, hw b hb1 i]; exact abs_add_le _ _
            have h5 : ((∑ i, (wval A T L' b d i).natAbs : ℕ) : ℝ) ≤ ((3 * R : ℕ) : ℝ) := by
              push_cast at h4 ⊢; linarith [not_le.1 hb2]
            exact_mod_cast h5
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hc₂
    have h4 := mul_le_mul_of_nonneg_left hnear hZ.le
    have h5 := mul_nonneg hZ.le hc₁
    have h6 : c₂ * (Z / 2 * ρ ^ (3 * R)) = Z * (c₂ * ρ ^ (3 * R) / 2) := by ring
    linarith
  · -- far from the center
    have h1 : |sg| ≤ Z * c₁ := by
      have h2 : sg = ∑ x, σ x * ∑ b ∈ agree E e, if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then 1 else 0 := by
        simp only [sg]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have h3 : ∀ x, (∑ b ∈ agree E e, if ∀ i, wval A T L' b d i = (B * z i x : ℕ) then (1 : ℝ) else 0) ≤ tl * Z :=
        fun x => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          refine le_trans (Nat.cast_le.2 (card_le_card fun b hb => ?_)) hdev
          obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
          refine mem_filter.2 ⟨hb1, ?_⟩
          have h4 : ∑ i, |u i| ≤ ∑ i, |D b i| + (Fintype.card ι * (B * q) : ℕ) := by
            have h5 : ((Fintype.card ι * (B * q) : ℕ) : ℝ) = ∑ _i : ι, ((B * q : ℕ) : ℝ) := by
              rw [Finset.sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
            rw [h5, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            have h6 := hw b hb1 i
            rw [hb2 i] at h6
            have h7 : u i = -D b i + ((B * z i x : ℕ) : ℝ) := by push_cast at h6 ⊢; linarith
            rw [h7]
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ ((B * z i x : ℕ) : ℝ) from Nat.cast_nonneg _)]
            have : ((B * z i x : ℕ) : ℝ) ≤ ((B * q : ℕ) : ℝ) := Nat.cast_le.2 (Nat.mul_le_mul_left _ (hz i x))
            linarith
          have h5 : ((Fintype.card ι * (B * q) : ℕ) : ℝ) ≤ R := Nat.cast_le.2 hR
          linarith
      have h0 : 0 ≤ tl * Z := (Nat.cast_nonneg _).trans hdev
      rw [h2]
      calc _ ≤ ∑ x, |σ x| * (tl * Z) := (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num)]
            exact h3 x)
        _ ≤ Q * (tl * Z) := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hσ1 h0
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right hfar hZ.le; linarith
    have := (abs_le.1 h1).1
    have := mul_nonneg hc₂ hρsum
    linarith

end Law

/-- Averages over completions. -/
theorem sum_mul_nonneg_of_agree {β : Type} [Fintype β] [DecidableEq β] (E : Finset β) (μ φ : (β → Bool) → ℝ)
    (hφ : ∀ b, 0 ≤ φ b) (hdep : ∀ b b', (∀ a ∈ E, b a = b' a) → φ b = φ b')
    (hμ : ∀ e, 0 ≤ ∑ b ∈ agree E e, μ b) : 0 ≤ ∑ b, μ b * φ b := by
  have h1 : (2 : ℝ) ^ Eᶜ.card * ∑ b, μ b * φ b = ∑ e, φ e * ∑ b ∈ agree E e, μ b := by
    have h2 : ∀ e, φ e * ∑ b ∈ agree E e, μ b = ∑ b, if b ∈ agree E e then μ b * φ b else 0 := fun e => by
      rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hdep b e (mem_filter.1 hb).2, mul_comm]
    simp only [h2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 : ∀ e, (b ∈ agree E e) ↔ e ∈ agree E b := fun e => by
      simp only [agree, mem_filter, mem_univ, true_and]
      exact forall₂_congr fun a _ => eq_comm
    simp only [h3]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_agree, nsmul_eq_mul]
    push_cast; rfl
  have h2 : 0 ≤ ∑ e, φ e * ∑ b ∈ agree E e, μ b := Finset.sum_nonneg fun e _ => mul_nonneg (hφ e) (hμ e)
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

end ConsistentRankingLawsEveryFixedFractionBelowOne
