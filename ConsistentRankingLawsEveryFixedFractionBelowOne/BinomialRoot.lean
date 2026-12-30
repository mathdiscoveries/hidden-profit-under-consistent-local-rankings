/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field

/-!
# The square root of a binomial density changes slowly

The binomial density with `l` fair trials is placed on the residues modulo `Θ`, for `l + 1 < Θ`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- A sum against the next row of Pascal's triangle. -/
theorem sum_choose_succ_mul (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (n + 2), ((n + 1).choose i : ℝ) * f i =
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (f i + f (i + 1)) := by
  rw [Finset.sum_range_succ', Nat.choose_zero_right]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ range (n + 1), (n.choose (i + 1) : ℝ) * f (i + 1) + ((1 : ℕ) : ℝ) * f 0 =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * f i := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Finset.sum_range_succ' (fun i => (n.choose i : ℝ) * f i),
      Nat.choose_zero_right]
    simp
  linarith

/-- The variance of a sum of fair signs. -/
theorem sum_choose_mul_sq (n : ℕ) : ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((n : ℝ) - 2 * i) ^ 2 = (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ_mul]
    have h1 : ∀ i : ℕ, (n.choose i : ℝ) * ((((n + 1 : ℕ) : ℝ) - 2 * i) ^ 2 + (((n + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) ^ 2) =
        2 * ((n.choose i : ℝ) * ((n : ℝ) - 2 * i) ^ 2) + 2 * (n.choose i : ℝ) := fun i => by push_cast; ring
    have h2 : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih, h2, pow_succ]; push_cast; ring

/-- The square of a difference of square roots. -/
theorem sq_sqrt_sub_le {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b = c) (ht : a - b = c * t) :
    (√a - √b) ^ 2 ≤ c * t ^ 2 := by
  have h1 : (√a - √b) ^ 2 * (√a + √b) ^ 2 = (a - b) ^ 2 := by
    rw [← mul_pow, ← Real.sq_sqrt ha, ← Real.sq_sqrt hb]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  have h2 : c ≤ (√a + √b) ^ 2 := by
    have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hc0 : 0 ≤ c := by linarith
  rcases hc0.lt_or_eq with h | h
  · refine le_of_mul_le_mul_right ?_ h
    calc _ ≤ (√a - √b) ^ 2 * (√a + √b) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = c * t ^ 2 * c := by rw [h1, ht]; ring
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    rw [ha', hb', ← h]; simp

section

variable {Θ : ℕ} [NeZero Θ]

/-- The binomial density with `l` fair trials. -/
def binom (l : ℕ) (y : ZMod Θ) : ℝ := (l.choose y.val : ℝ) / 2 ^ l

omit [NeZero Θ] in
theorem binom_nonneg (l : ℕ) (y : ZMod Θ) : 0 ≤ binom l y := by unfold binom; positivity

/-- A sum over residues as a sum over a range. -/
theorem sum_zmod_val (f : ℕ → ℝ) : ∑ y : ZMod Θ, f y.val = ∑ i ∈ range Θ, f i := by
  refine Finset.sum_nbij' (fun y => y.val) (fun i => (i : ZMod Θ)) (fun y _ => mem_range.2 y.val_lt)
    (fun _ _ => mem_univ _) (fun y _ => ZMod.natCast_zmod_val y) (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi))
    fun _ _ => rfl

omit [NeZero Θ] in
theorem sum_range_large {l : ℕ} (h : l < Θ) (f : ℕ → ℝ) (hf : ∀ i, l < i → f i = 0) :
    ∑ i ∈ range Θ, f i = ∑ i ∈ range (l + 1), f i := by
  refine (Finset.sum_subset (range_subset_range.2 h) fun i _ hi => hf i ?_).symm
  rw [mem_range] at hi; omega

theorem sum_binom {l : ℕ} (h : l < Θ) : ∑ y : ZMod Θ, binom l y = 1 := by
  simp only [binom]
  rw [sum_zmod_val fun i => (l.choose i : ℝ) / 2 ^ l,
    sum_range_large h _ fun i hi => by rw [Nat.choose_eq_zero_of_lt hi]; simp, ← Finset.sum_div]
  have h2 : ∑ i ∈ range (l + 1), (l.choose i : ℝ) = 2 ^ l := by exact_mod_cast Nat.sum_range_choose l
  rw [h2, div_self (by positivity)]

/-- **Slow change.** -/
theorem sum_sq_sqrt_binom_sub_le {l : ℕ} (h : l + 1 < Θ) :
    ∑ y : ZMod Θ, (√(binom l y) - √(binom l (y - 1))) ^ 2 ≤ 2 / ((l : ℝ) + 1) := by
  have hone : (1 : ZMod Θ) = ((1 : ℕ) : ZMod Θ) := Nat.cast_one.symm
  -- the density at the previous residue
  have hprev : ∀ y : ZMod Θ, binom l (y - 1) = if y.val = 0 then 0 else (l.choose (y.val - 1) : ℝ) / 2 ^ l := fun y => by
    split
    · rename_i h0
      have h1 : y = 0 := (ZMod.val_eq_zero y).1 h0
      have h2 : (y - 1) = ((Θ - 1 : ℕ) : ZMod Θ) := by
        rw [h1, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      rw [binom, h2, ZMod.val_cast_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rename_i h0
      have h2 : (y - 1) = ((y.val - 1 : ℕ) : ZMod Θ) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [binom, h2, ZMod.val_cast_of_lt (by have := y.val_lt; omega)]
  have h1 : ∀ y : ZMod Θ, (√(binom l y) - √(binom l (y - 1))) ^ 2 ≤
      ((l + 1).choose y.val : ℝ) / 2 ^ l * ((((l + 1 : ℕ) : ℝ) - 2 * y.val) / ((l : ℝ) + 1)) ^ 2 := fun y => by
    refine sq_sqrt_sub_le (binom_nonneg l y) (binom_nonneg l _) ?_ ?_
    · rw [hprev, binom]
      split
      · rename_i h0; rw [h0]; simp
      · rename_i h0
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hi, Nat.succ_sub_one, Nat.choose_succ_succ]; push_cast; ring
    · rw [hprev, binom]
      split
      · rename_i h0; rw [h0]; have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
        simp; exact hl
      · rename_i h0
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hi, Nat.succ_sub_one]
        have h2 : ((l + 1 : ℕ) : ℝ) * (l.choose i : ℝ) = ((l + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq l i
        have h3 : ((l + 1).choose (i + 1) : ℝ) = (l.choose i : ℝ) + (l.choose (i + 1) : ℝ) := by
          rw [Nat.choose_succ_succ]; push_cast; ring
        have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
        rw [div_sub_div_same, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        push_cast at h2 ⊢
        have h4 : ((l.choose (i + 1) : ℝ) - l.choose i) * (l + 1) =
            ((l + 1).choose (i + 1) : ℝ) * (l + 1 - 2 * (i + 1)) := by linear_combination -(l + 1 : ℝ) * h3 - 2 * h2
        linear_combination (2 : ℝ) ^ l * h4
  refine (Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
  rw [sum_zmod_val fun i => ((l + 1).choose i : ℝ) / 2 ^ l * ((((l + 1 : ℕ) : ℝ) - 2 * i) / ((l : ℝ) + 1)) ^ 2,
    sum_range_large h _ fun i hi => by rw [Nat.choose_eq_zero_of_lt hi]; simp]
  have h2 : ∀ i : ℕ, ((l + 1).choose i : ℝ) / 2 ^ l * ((((l + 1 : ℕ) : ℝ) - 2 * i) / ((l : ℝ) + 1)) ^ 2 =
      (((l + 1).choose i : ℝ) * (((l + 1 : ℕ) : ℝ) - 2 * i) ^ 2) / (2 ^ l * ((l : ℝ) + 1) ^ 2) := fun i => by
    rw [div_pow, div_mul_div_comm]
  simp only [h2]
  rw [← Finset.sum_div, sum_choose_mul_sq, pow_succ]
  push_cast
  field_simp

end

end ConsistentRankingLawsEveryFixedFractionBelowOne
