/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Characters
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Fourier transforms of a product density

`g j` is the square root of a probability density on the residues modulo `Θ`, one for each group `j`. For a set
`I` of groups, the mass of the transform of the product on the frequencies with many exceptional coordinates in `I` is bounded
through the squared differences of the `g j` with `j ∈ I`. Under the spreading and size
hypotheses of `card_goodSet_le`, the number of `θ` for which the frequency `w + Aᵀ θ` has few exceptional coordinates is
bounded too.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Fourier

variable {Θ : ℕ} [NeZero Θ]

/-- The Fourier transform in one variable. -/
def hat (g : ZMod Θ → ℂ) (w : ZMod Θ) : ℂ := ∑ y, g y * ee (-(w * y))

/-- **Parseval** in one variable. -/
theorem sum_norm_hat (g : ZMod Θ → ℂ) : ∑ w, ‖hat g w‖ ^ 2 = Θ * ∑ y, ‖g y‖ ^ 2 := by
  have h1 : ((∑ w, ‖hat g w‖ ^ 2 : ℝ) : ℂ) = ((Θ * ∑ y, ‖g y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h2 : ∀ w, (‖hat g w‖ : ℂ) ^ 2 = ∑ y, ∑ y', g y * starRingEnd ℂ (g y') * ee (w * (y' - y)) := fun w => by
      rw [← Complex.mul_conj', hat, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [map_mul, ← ee_neg, neg_neg, show w * (y' - y) = -(w * y) + w * y' by ring, ee_add]; ring
    simp only [h2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · rw [← Finset.mul_sum, sum_ee_mul, sub_self, ite_eq_left rfl, Complex.mul_conj']; ring
    · intro y' _ hy'
      rw [← Finset.mul_sum, sum_ee_mul, ite_eq_right (sub_ne_zero.2 hy'), mul_zero]
    · exact fun h => absurd (mem_univ y) h
  exact_mod_cast h1

/-- The transform of a difference. -/
theorem hat_sub_shift (g : ZMod Θ → ℂ) (w : ZMod Θ) : hat (fun y => g y - g (y - 1)) w = (1 - ee (-w)) * hat g w := by
  have h1 : ∑ y, g (y - 1) * ee (-(w * y)) = ee (-w) * hat g w := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod Θ)), hat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show -(w * (y + 1)) = -(w * y) + -w by ring, ee_add]; ring
  simp only [hat, sub_mul, Finset.sum_sub_distrib]
  rw [h1, one_mul]; rfl

/-- The transform of a slowly changing density is small away from zero. -/
theorem sum_norm_hat_far (g : ZMod Θ → ℂ) {τ : ℕ} (hτ : 0 < τ) :
    ∑ w ∈ univ.filter (fun w : ZMod Θ => τ < 2 * dist0 w), ‖hat g w‖ ^ 2 ≤
      Θ * ((Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ∑ y, ‖g y - g (y - 1)‖ ^ 2) := by
  have hΘ : (0 : ℝ) < Θ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Θ)
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have h1 : ∀ w ∈ univ.filter (fun w : ZMod Θ => τ < 2 * dist0 w), ‖hat g w‖ ^ 2 ≤
      (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ‖hat (fun y => g y - g (y - 1)) w‖ ^ 2 := fun w hw => by
    have h2 := (mem_filter.1 hw).2
    have h3 : (τ : ℝ) ≤ 2 * dist0 w := by exact_mod_cast h2.le
    have h4 := le_norm_ee_sub_one (-w)
    rw [dist0_neg, norm_sub_rev] at h4
    have h5 : 2 * (τ : ℝ) / Θ ≤ ‖1 - ee (-w)‖ := le_trans (div_le_div_of_nonneg_right (by linarith) hΘ.le) h4
    rw [hat_sub_shift, norm_mul, mul_pow, ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    have h6 : (2 * (τ : ℝ) / Θ) ^ 2 ≤ ‖1 - ee (-w)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    calc (1 : ℝ) = (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * (2 * (τ : ℝ) / Θ) ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  calc _ ≤ ∑ w ∈ univ.filter (fun w : ZMod Θ => τ < 2 * dist0 w),
        (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ‖hat (fun y => g y - g (y - 1)) w‖ ^ 2 := Finset.sum_le_sum h1
    _ ≤ ∑ w, (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ‖hat (fun y => g y - g (y - 1)) w‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum, sum_norm_hat]; ring

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **Parseval** in several variables. -/
theorem sum_norm_hat_pi (G : (J → ZMod Θ) → ℂ) :
    ∑ w : J → ZMod Θ, ‖∑ y, G y * ee (-dotp w y)‖ ^ 2 = (Θ : ℝ) ^ Fintype.card J * ∑ y, ‖G y‖ ^ 2 := by
  have h1 : ((∑ w : J → ZMod Θ, ‖∑ y, G y * ee (-dotp w y)‖ ^ 2 : ℝ) : ℂ) =
      (((Θ : ℝ) ^ Fintype.card J * ∑ y, ‖G y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h2 : ∀ w : J → ZMod Θ, (‖∑ y, G y * ee (-dotp w y)‖ : ℂ) ^ 2 =
        ∑ y, ∑ y', G y * starRingEnd ℂ (G y') * ee (dotp w (y' - y)) := fun w => by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [map_mul, ← ee_neg, neg_neg, dotp_sub_right, sub_eq_neg_add, ee_add]; ring
    simp only [h2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · rw [← Finset.mul_sum, sum_ee_dotp, sub_self, ite_eq_left rfl, Complex.mul_conj']; ring
    · intro y' _ hy'
      rw [← Finset.mul_sum, sum_ee_dotp, ite_eq_right (sub_ne_zero.2 hy'), mul_zero]
    · exact fun h => absurd (mem_univ y) h
  exact_mod_cast h1

/-- The transform of a product of functions of single variables. -/
def hatProd (g : J → ZMod Θ → ℂ) (w : J → ZMod Θ) : ℂ := ∏ j, hat (g j) (w j)

theorem hatProd_eq (g : J → ZMod Θ → ℂ) (w : J → ZMod Θ) :
    hatProd g w = ∑ y : J → ZMod Θ, (∏ j, g j (y j)) * ee (-dotp w y) := by
  simp only [hatProd, hat]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, ← ee_sum, Finset.sum_neg_distrib]; rfl

/-- The coordinates of a frequency in `I` that are far from zero. -/
def exceptional (I : Finset J) (τ : ℕ) (w : J → ZMod Θ) : Finset J := I.filter fun j => τ < 2 * dist0 (w j)

/-- **Bad frequencies carry little mass.** -/
theorem sum_bad_le (g : J → ZMod Θ → ℂ) (hg : ∀ j, ∑ y, ‖g j y‖ ^ 2 = 1) (I : Finset J) {τ e₀ : ℕ} (hτ : 0 < τ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp : ∀ j ∈ I, (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ∑ y, ‖g j y - g j (y - 1)‖ ^ 2 ≤ p) :
    ∑ w ∈ univ.filter (fun w : J → ZMod Θ => e₀ ≤ (exceptional I τ w).card), ‖hatProd g w‖ ^ 2 ≤
      (Θ : ℝ) ^ Fintype.card J * (2 ^ Fintype.card J * p ^ e₀) := by
  have hΘ : (0 : ℝ) < Θ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Θ)
  let c : J → ZMod Θ → ℝ := fun j t => if j ∈ I ∧ τ < 2 * dist0 t then p⁻¹ else 1
  have hc : ∀ j t, 0 ≤ c j t := fun j t => by simp only [c]; split <;> positivity
  have h1 : ∀ w ∈ univ.filter (fun w : J → ZMod Θ => e₀ ≤ (exceptional I τ w).card), ‖hatProd g w‖ ^ 2 ≤
      p ^ e₀ * ∏ j, (c j (w j) * ‖hat (g j) (w j)‖ ^ 2) := fun w hw => by
    have h2 : ∏ j, c j (w j) = (p⁻¹) ^ (exceptional I τ w).card := by
      simp only [c]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2
      ext j; simp [exceptional]
    have h3 : 1 ≤ p ^ e₀ * (p⁻¹) ^ (exceptional I τ w).card := by
      calc (1 : ℝ) = p ^ e₀ * (p⁻¹) ^ e₀ := by rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hp0).2 hp1) (mem_filter.1 hw).2)
          (by positivity)
    rw [Finset.prod_mul_distrib, h2, ← mul_assoc, hatProd, norm_prod, Finset.prod_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) h3
  have h4 : ∀ j, ∑ t, c j t * ‖hat (g j) t‖ ^ 2 ≤ Θ * 2 := fun j => by
    have h5 : ∑ t, ‖hat (g j) t‖ ^ 2 = Θ := by rw [sum_norm_hat, hg, mul_one]
    by_cases hj : j ∈ I
    · have h6 := (sum_norm_hat_far (g j) hτ).trans (mul_le_mul_of_nonneg_left (hp j hj) hΘ.le)
      have h7 : ∀ t, c j t * ‖hat (g j) t‖ ^ 2 ≤
          p⁻¹ * (if τ < 2 * dist0 t then ‖hat (g j) t‖ ^ 2 else 0) + ‖hat (g j) t‖ ^ 2 := fun t => by
        by_cases h8 : τ < 2 * dist0 t
        · simp only [c, hj, h8, and_self, ite_true]; linarith [sq_nonneg ‖hat (g j) t‖]
        · simp only [c, hj, h8, and_false, ite_false]; linarith
      refine (Finset.sum_le_sum fun t _ => h7 t).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, h5]
      have h9 : p⁻¹ * ∑ t ∈ univ.filter (fun w : ZMod Θ => τ < 2 * dist0 w), ‖hat (g j) t‖ ^ 2 ≤ Θ := by
        rw [inv_mul_le_iff₀ hp0]; linarith
      linarith
    · simp only [c, hj, false_and, ite_false, one_mul]
      rw [h5]; linarith
  calc _ ≤ ∑ w ∈ univ.filter (fun w : J → ZMod Θ => e₀ ≤ (exceptional I τ w).card),
        p ^ e₀ * ∏ j, (c j (w j) * ‖hat (g j) (w j)‖ ^ 2) := Finset.sum_le_sum h1
    _ ≤ ∑ w : J → ZMod Θ, p ^ e₀ * ∏ j, (c j (w j) * ‖hat (g j) (w j)‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
          mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => mul_nonneg (hc j _) (sq_nonneg _))
    _ = p ^ e₀ * ∏ j, ∑ t, c j t * ‖hat (g j) t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ p ^ e₀ * ∏ _j : J, ((Θ : ℝ) * 2) := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun j _ => Finset.sum_nonneg fun t _ => mul_nonneg (hc j t) (sq_nonneg _)) fun j _ => h4 j) (by positivity)
    _ = _ := by rw [Finset.prod_const, card_univ, mul_pow]; ring

/-! ## Frequencies reached by the matrix -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product of the transposed matrix with a vector. -/
def tmul (A : ι → J → ℕ) (θ : ι → ZMod Θ) : J → ZMod Θ := fun j => ∑ i, (A i j : ZMod Θ) * θ i

/-- The product of the matrix with a vector. -/
def mulA (A : ι → J → ℕ) (y : J → ZMod Θ) : ι → ZMod Θ := fun i => ∑ j, (A i j : ZMod Θ) * y j

omit [NeZero Θ] [DecidableEq J] [DecidableEq ι] in
theorem dotp_tmul (A : ι → J → ℕ) (θ : ι → ZMod Θ) (y : J → ZMod Θ) : dotp (tmul A θ) y = dotp θ (mulA A y) := by
  simp only [dotp, tmul, mulA, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The points `θ` from which the frequency `w + Aᵀ θ` is good. -/
def goodSet (A : ι → J → ℕ) (I : Finset J) (τ e₀ : ℕ) (w : J → ZMod Θ) : Finset (ι → ZMod Θ) :=
  univ.filter fun θ => (exceptional I τ (w + tmul A θ)).card < e₀

/-- The coordinates in which two points stay apart after multiplication by `B`. -/
def apart (B τ : ℕ) (θ θ₀ : ι → ZMod Θ) : Finset ι :=
  univ.filter fun i => 2 * B * τ < dist0 ((B : ZMod Θ) * (θ i - θ₀ i))

/-- **Two good points are close in most coordinates.** -/
theorem card_apart_lt (A : ι → J → ℕ) (I : Finset J) {τ e₀ t₀ g₀ B : ℕ} (hI : t₀ + 2 * e₀ ≤ I.card)
    (hA : ∀ θ : ι → ZMod Θ, g₀ ≤ (univ.filter fun i => 2 * B * τ < dist0 ((B : ZMod Θ) * θ i)).card →
        (univ.filter fun j => dist0 (∑ i, (A i j : ZMod Θ) * θ i) ≤ τ).card < t₀)
    {w : J → ZMod Θ} {θ θ₀ : ι → ZMod Θ} (h : θ ∈ goodSet A I τ e₀ w) (h₀ : θ₀ ∈ goodSet A I τ e₀ w) :
    (apart B τ θ θ₀).card < g₀ := by
  by_contra hcon
  have h1 := hA (fun i => θ i - θ₀ i) (not_lt.1 hcon)
  have h2 : I ⊆ (univ.filter fun j => dist0 (∑ i, (A i j : ZMod Θ) * (θ i - θ₀ i)) ≤ τ) ∪
      (exceptional I τ (w + tmul A θ) ∪ exceptional I τ (w + tmul A θ₀)) := by
    intro j hj
    by_cases h3 : j ∈ exceptional I τ (w + tmul A θ) ∪ exceptional I τ (w + tmul A θ₀)
    · exact mem_union_right _ h3
    · rw [mem_union, not_or] at h3
      simp only [exceptional, mem_filter, hj, true_and, not_lt] at h3
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h4 : ∑ i, (A i j : ZMod Θ) * (θ i - θ₀ i) = (w + tmul A θ) j - (w + tmul A θ₀) j := by
        simp only [Pi.add_apply, tmul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [h4]
      have := dist0_sub_le ((w + tmul A θ) j) ((w + tmul A θ₀) j)
      omega
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_union_le (exceptional I τ (w + tmul A θ)) (exceptional I τ (w + tmul A θ₀))
  have h5 := (mem_filter.1 h).2
  have h6 := (mem_filter.1 h₀).2
  omega

/-- **The good set is small.** -/
theorem card_goodSet_le (A : ι → J → ℕ) (I : Finset J) {τ e₀ t₀ g₀ B : ℕ} (hB : 0 < B) (hI : t₀ + 2 * e₀ ≤ I.card)
    (hA : ∀ θ : ι → ZMod Θ, g₀ ≤ (univ.filter fun i => 2 * B * τ < dist0 ((B : ZMod Θ) * θ i)).card →
        (univ.filter fun j => dist0 (∑ i, (A i j : ZMod Θ) * θ i) ≤ τ).card < t₀)
    (ϱ : ℝ) (hϱ : ((B * (2 * (2 * B * τ) + 1) : ℕ) : ℝ) ≤ ϱ * Θ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (w : J → ZMod Θ) :
    ((goodSet A I τ e₀ w).card : ℝ) ≤
      (Θ : ℝ) ^ Fintype.card ι * (2 ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀)) := by
  have hΘ : (0 : ℝ) < Θ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Θ)
  rcases (goodSet A I τ e₀ w).eq_empty_or_nonempty with h0 | ⟨θ₀, h₀⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  let near : Finset (ZMod Θ) := univ.filter fun t => dist0 ((B : ZMod Θ) * t) ≤ 2 * B * τ
  have hnear : (near.card : ℝ) ≤ ϱ * Θ := le_trans (by exact_mod_cast card_dist0_mul_le B hB (2 * B * τ)) hϱ
  let box : Finset ι → Finset (ι → ZMod Θ) := fun E => Fintype.piFinset fun i => if i ∈ E then univ else
    near.map (Equiv.addRight (θ₀ i)).toEmbedding
  have h1 : goodSet A I τ e₀ w ⊆ (univ.filter fun E : Finset ι => E.card < g₀).biUnion box := by
    intro θ hθ
    refine mem_biUnion.2 ⟨apart B τ θ θ₀, mem_filter.2 ⟨mem_univ _, card_apart_lt A I hI hA hθ h₀⟩, ?_⟩
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i ∈ apart B τ θ θ₀
    · rw [ite_eq_left hi]; exact mem_univ _
    · rw [ite_eq_right hi]
      refine mem_map.2 ⟨θ i - θ₀ i, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      exact not_lt.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
  have h2 : ∀ E ∈ univ.filter (fun E : Finset ι => E.card < g₀), ((box E).card : ℝ) ≤
      (Θ : ℝ) ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀) := fun E hE => by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc _ ≤ ∏ i, (if i ∈ E then (Θ : ℝ) else ϱ * Θ) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => by
          split
          · rw [card_univ, ZMod.card]
          · rw [card_map]; exact hnear
      _ = (Θ : ℝ) ^ Fintype.card ι * ϱ ^ (Fintype.card ι - E.card) := by
          have h3 : ∀ i, (if i ∈ E then (Θ : ℝ) else ϱ * Θ) = Θ * if i ∈ E then 1 else ϱ := fun i => by
            split <;> ring
          simp only [h3]
          rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Finset.prod_ite, Finset.prod_const_one, one_mul,
            Finset.prod_const]
          congr 2
          rw [← card_compl]; congr 1; ext i; simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hϱ0 hϱ1 ?_) (by positivity)
          have := (mem_filter.1 hE).2; omega
  calc _ ≤ ((∑ E ∈ univ.filter (fun E : Finset ι => E.card < g₀), (box E).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _E ∈ univ.filter (fun E : Finset ι => E.card < g₀), (Θ : ℝ) ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀) := by
        rw [Nat.cast_sum]; exact Finset.sum_le_sum h2
    _ ≤ ∑ _E : Finset ι, (Θ : ℝ) ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by rw [Finset.sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; ring

/-- The sum of the squares of partial averages of the transform, over sets of `θ` that may depend on the frequency. -/
theorem sum_sq_average_le (A : ι → J → ℕ) (F : (J → ZMod Θ) → ℝ)
    (Dset : (J → ZMod Θ) → Finset (ι → ZMod Θ)) (P : (J → ZMod Θ) → Prop) [DecidablePred P]
    (hP : ∀ w, ∀ θ ∈ Dset w, P (w + tmul A θ)) (δ : ℝ) (hδ : ∀ w, ((Dset w).card : ℝ) ≤ (Θ : ℝ) ^ Fintype.card ι * δ)
    (hδ0 : 0 ≤ δ) :
    ∑ w, (((Θ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ θ ∈ Dset w, F (w + tmul A θ)) ^ 2 ≤
      δ * ∑ w ∈ univ.filter P, F w ^ 2 := by
  have hΘ : (0 : ℝ) < (Θ : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Θ)) _
  set c := (Θ : ℝ) ^ Fintype.card ι
  have h1 : ∀ w, (c⁻¹ * ∑ θ ∈ Dset w, F (w + tmul A θ)) ^ 2 ≤
      δ * c⁻¹ * ∑ θ : ι → ZMod Θ, if P (w + tmul A θ) then F (w + tmul A θ) ^ 2 else 0 := fun w => by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Dset w) (f := fun θ => F (w + tmul A θ))
    have h3 : ∑ θ ∈ Dset w, F (w + tmul A θ) ^ 2 ≤
        ∑ θ : ι → ZMod Θ, if P (w + tmul A θ) then F (w + tmul A θ) ^ 2 else 0 := by
      rw [Finset.sum_congr rfl fun θ hθ => (ite_eq_left (hP w θ hθ)).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split <;> positivity
    have h4 : 0 ≤ ∑ θ ∈ Dset w, F (w + tmul A θ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ = c⁻¹ ^ 2 * (∑ θ ∈ Dset w, F (w + tmul A θ)) ^ 2 := mul_pow _ _ _
      _ ≤ c⁻¹ ^ 2 * ((c * δ) * ∑ θ ∈ Dset w, F (w + tmul A θ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (hδ w) h4)) (by positivity)
      _ = δ * c⁻¹ * ∑ θ ∈ Dset w, F (w + tmul A θ) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (Finset.sum_le_sum fun w _ => h1 w).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h5 : ∀ θ : ι → ZMod Θ, ∑ w : J → ZMod Θ, (if P (w + tmul A θ) then F (w + tmul A θ) ^ 2 else 0) =
      ∑ w ∈ univ.filter P, F w ^ 2 := fun θ => by
    rw [Finset.sum_filter]
    exact Equiv.sum_comp (Equiv.addRight (tmul A θ)) fun w => if P w then F w ^ 2 else 0
  simp only [h5]
  rw [Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  change δ * c⁻¹ * (c * _) = _
  field_simp

end Fourier

end ConsistentRankingLawsEveryFixedFractionBelowOne
