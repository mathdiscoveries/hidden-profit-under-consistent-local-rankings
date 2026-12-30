/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Characters
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An integer matrix that spreads frequencies

Each column of the matrix is a sum of `D` random terms `k e_i`. If many coordinates of a vector `θ` modulo `Θ` stay away
from zero after multiplication by `B = K!`, then few columns have a small product with `θ`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Matrix

variable {Θ : ℕ} [NeZero Θ] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of `(k + 1) θ_i` over a list of draws `(i, k)`. The index `k` counts the multipliers from zero. -/
def drawSum {D K : ℕ} (w : Fin D → ι × Fin K) (θ : ι → ZMod Θ) : ZMod Θ :=
  ∑ a, (((w a).2.1 + 1 : ℕ) : ZMod Θ) * θ (w a).1

omit [NeZero Θ] in
/-- Two multipliers of a hit cannot both bring the sum close to zero. -/
theorem card_multiplier_le_one {K τ : ℕ} (c t : ZMod Θ) (h : 2 * K.factorial * τ < dist0 ((K.factorial : ZMod Θ) * t)) :
    (univ.filter fun k : Fin K => dist0 (c + ((k.1 + 1 : ℕ) : ZMod Θ) * t) ≤ τ).card ≤ 1 := by
  refine card_le_one.2 fun k hk l hl => ?_
  by_contra hne
  wlog hlt : l < k generalizing k l
  · exact this l hl k hk (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
  have h1 := (mem_filter.1 hk).2
  have h2 := (mem_filter.1 hl).2
  have hlt' : l.1 < k.1 := hlt
  have h3 : dist0 (((k.1 - l.1 : ℕ) : ZMod Θ) * t) ≤ 2 * τ := by
    have h4 : (((k.1 - l.1 : ℕ) : ZMod Θ) * t) =
        (c + ((k.1 + 1 : ℕ) : ZMod Θ) * t) - (c + ((l.1 + 1 : ℕ) : ZMod Θ) * t) := by
      rw [Nat.cast_sub hlt'.le]; push_cast; ring
    rw [h4]
    exact (dist0_sub_le _ _).trans (by omega)
  obtain ⟨e, he⟩ : (k.1 - l.1) ∣ K.factorial := Nat.dvd_factorial (by omega) (by omega)
  have h5 : dist0 ((K.factorial : ZMod Θ) * t) ≤ e * (2 * τ) := by
    rw [he, mul_comm (k.1 - l.1) e, Nat.cast_mul, mul_assoc]
    exact (dist0_natCast_mul_le _ _).trans (Nat.mul_le_mul_left e h3)
  have h6 : e ≤ K.factorial := Nat.le_of_dvd (Nat.factorial_pos K) ⟨_, he.trans (mul_comm _ _)⟩
  have h7 : e * (2 * τ) ≤ K.factorial * (2 * τ) := Nat.mul_le_mul_right _ h6
  have h8 : K.factorial * (2 * τ) = 2 * K.factorial * τ := by ring
  omega

omit [NeZero Θ] in
/-- The number of draws of one column whose product with `θ` is close to zero: either all draws miss the coordinates of
`H`, or a hit occurs and at most one multiplier in `K` works. -/
theorem card_drawSum_le {K τ : ℕ} (hK : 0 < K) (θ : ι → ZMod Θ) (H : Finset ι)
    (hH : ∀ i ∈ H, 2 * K.factorial * τ < dist0 ((K.factorial : ZMod Θ) * θ i)) :
    ∀ (D : ℕ) (c : ZMod Θ), ((univ.filter fun w : Fin D → ι × Fin K => dist0 (c + drawSum w θ) ≤ τ).card : ℝ) ≤
      (((Fintype.card ι : ℝ) - H.card) * K) ^ D + ((Fintype.card ι : ℝ) * K) ^ D / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hHι : (H.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ H
  intro D
  induction D with
  | zero =>
    intro c
    refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero, pow_zero, Nat.cast_one]
    linarith [div_nonneg zero_le_one hK'.le]
  | succ D ih =>
    intro c
    set mis : ℝ := ((Fintype.card ι : ℝ) - H.card) * K with hmis
    set tot : ℝ := (Fintype.card ι : ℝ) * K with htot
    have hmis0 : 0 ≤ mis := mul_nonneg (by linarith) hK'.le
    have htot0 : 0 ≤ tot := by positivity
    -- split off the first draw
    have h1 : ((univ.filter fun w : Fin (D + 1) → ι × Fin K => dist0 (c + drawSum w θ) ≤ τ).card : ℝ) =
        ∑ i, ∑ k : Fin K, ((univ.filter fun w : Fin D → ι × Fin K =>
          dist0 (c + ((k.1 + 1 : ℕ) : ZMod Θ) * θ i + drawSum w θ) ≤ τ).card : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (D + 1) => ι × Fin K), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
      have : drawSum (Fin.consEquiv (fun _ : Fin (D + 1) => ι × Fin K) ((i, k), w)) θ =
          ((k.1 + 1 : ℕ) : ZMod Θ) * θ i + drawSum w θ := by
        simp [drawSum, Fin.consEquiv, Fin.sum_univ_succ]
      rw [this, add_assoc]
    have hhit : ∀ i ∈ H, ∑ k : Fin K, ((univ.filter fun w : Fin D → ι × Fin K =>
        dist0 (c + ((k.1 + 1 : ℕ) : ZMod Θ) * θ i + drawSum w θ) ≤ τ).card : ℝ) ≤ tot ^ D := fun i hi => by
      have h2 : ∑ k : Fin K, (univ.filter fun w : Fin D → ι × Fin K =>
          dist0 (c + ((k.1 + 1 : ℕ) : ZMod Θ) * θ i + drawSum w θ) ≤ τ).card ≤
          ∑ _w : Fin D → ι × Fin K, 1 := by
        simp only [card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← card_filter]
        refine le_trans (le_of_eq (congrArg card (filter_congr fun k _ => ?_)))
          (card_multiplier_le_one (c + drawSum w θ) (θ i) (hH i hi))
        rw [add_right_comm]
      have h3 : (∑ _w : Fin D → ι × Fin K, 1) = (Fintype.card ι * K) ^ D := by simp
      rw [h3] at h2
      rw [htot]; exact_mod_cast h2
    have hmiss : ∀ i ∉ H, ∑ k : Fin K, ((univ.filter fun w : Fin D → ι × Fin K =>
        dist0 (c + ((k.1 + 1 : ℕ) : ZMod Θ) * θ i + drawSum w θ) ≤ τ).card : ℝ) ≤ K * (mis ^ D + tot ^ D / K) :=
      fun i _ => (Finset.sum_le_sum fun k _ => ih _).trans (le_of_eq (by simp; ring))
    rw [h1, ← Finset.sum_add_sum_compl H]
    calc _ ≤ ∑ _i ∈ H, tot ^ D + ∑ _i ∈ Hᶜ, K * (mis ^ D + tot ^ D / K) :=
          add_le_add (Finset.sum_le_sum hhit) (Finset.sum_le_sum fun i hi => hmiss i (mem_compl.1 hi))
      _ = mis ^ (D + 1) + tot ^ (D + 1) / K := by
          rw [Finset.sum_const, Finset.sum_const, card_compl, nsmul_eq_mul, nsmul_eq_mul,
            Nat.cast_sub (card_le_univ H), pow_succ, pow_succ]
          simp only [hmis, htot]
          field_simp
          ring

/-- The matrix whose columns are the sums of the draws. -/
def drawMatrix {J : Type} {D K : ℕ} (w : J → Fin D → ι × Fin K) (i : ι) (j : J) : ℕ :=
  ∑ a, if (w j a).1 = i then (w j a).2.1 + 1 else 0

omit [NeZero Θ] in
theorem sum_drawMatrix_mul {J : Type} {D K : ℕ} (w : J → Fin D → ι × Fin K) (θ : ι → ZMod Θ) (j : J) :
    ∑ i, (drawMatrix w i j : ZMod Θ) * θ i = drawSum (w j) θ := by
  simp only [drawMatrix, drawSum, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (w j a).1]
  · rw [ite_eq_left rfl]
  · intro i _ hi; rw [ite_eq_right (Ne.symm hi), Nat.cast_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem sum_drawMatrix_le {J : Type} {D K : ℕ} (w : J → Fin D → ι × Fin K) (j : J) : ∑ i, drawMatrix w i j ≤ D * K := by
  simp only [drawMatrix]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _a : Fin D, K := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq univ, ite_eq_left (mem_univ _)]; exact (w j a).2.2
    _ = D * K := by simp

/-- A weighted count of the tuples with many successes. -/
theorem card_many_le {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] (S : Finset α) (t : ℕ) :
    (((univ.filter fun w : J → α => t ≤ (univ.filter fun j => w j ∈ S).card).card : ℝ)) * 2 ^ t ≤
      ((Fintype.card α : ℝ) + S.card) ^ Fintype.card J := by
  have h1 : ∀ w : J → α, (2 : ℝ) ^ (univ.filter fun j => w j ∈ S).card = ∏ j, if w j ∈ S then 2 else 1 := fun w => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h2 : ∑ w : J → α, (2 : ℝ) ^ (univ.filter fun j => w j ∈ S).card = ((Fintype.card α : ℝ) + S.card) ^ Fintype.card J := by
    simp only [h1]
    have h3 : ∑ w : J → α, ∏ j, (if w j ∈ S then (2 : ℝ) else 1) = ∏ _j : J, ∑ a : α, if a ∈ S then (2 : ℝ) else 1 := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [h3, Finset.prod_const, card_univ]
    congr 1
    have h4 : ∀ a : α, (if a ∈ S then (2 : ℝ) else 1) = 1 + if a ∈ S then 1 else 0 := fun a => by split <;> norm_num
    simp only [h4, Finset.sum_add_distrib]
    simp
  rw [← h2, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  exact pow_le_pow_right₀ one_le_two (mem_filter.1 hw).2

/-- **A matrix that spreads frequencies.** The hypothesis `hcount` is the union bound over all vectors `θ`, where `p` bounds
the chance that one column is close to zero. Rows of large sum are set to zero at the end. -/
theorem exists_spread_matrix {J : Type} [Fintype J] [DecidableEq J] {D K τ g t₀ : ℕ} (hK : 0 < K)
    (p : ℝ) (hp : ∀ H : Finset ι, g < 2 * H.card + 1 → (1 - (H.card : ℝ) / Fintype.card ι) ^ D + 1 / K ≤ p)
    (hι : 0 < Fintype.card ι)
    (hcount : (Θ : ℝ) ^ Fintype.card ι * (1 + p) ^ Fintype.card J < 2 ^ t₀) (ρ : ℕ)
    (hρ : 2 * (D * K * Fintype.card J) < g * (ρ + 1)) :
    ∃ A : ι → J → ℕ, (∀ j, ∑ i, A i j ≤ D * K) ∧ (∀ i, ∑ j, A i j ≤ ρ) ∧
      ∀ θ : ι → ZMod Θ, g ≤ (univ.filter fun i => 2 * K.factorial * τ < dist0 ((K.factorial : ZMod Θ) * θ i)).card →
        (univ.filter fun j => dist0 (∑ i, (A i j : ZMod Θ) * θ i) ≤ τ).card < t₀ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hι' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  let far : (ι → ZMod Θ) → Finset ι := fun θ =>
    univ.filter fun i => 2 * K.factorial * τ < dist0 ((K.factorial : ZMod Θ) * θ i)
  let near : (ι → ZMod Θ) → Finset (Fin D → ι × Fin K) := fun θ => univ.filter fun w => dist0 (drawSum w θ) ≤ τ
  -- a choice of draws that works for all vectors with `g / 2` far coordinates
  obtain ⟨w, hw⟩ : ∃ w : J → Fin D → ι × Fin K, ∀ θ, g < 2 * (far θ).card + 1 →
      (univ.filter fun j => w j ∈ near θ).card < t₀ := by
    by_contra hcon
    push Not at hcon
    let tot : ℝ := (Fintype.card (Fin D → ι × Fin K) : ℝ)
    have htot : tot = ((Fintype.card ι : ℝ) * K) ^ D := by simp [tot]
    have htot0 : 0 < tot := by rw [htot]; positivity
    have h1 : ∀ θ, g < 2 * (far θ).card + 1 → ((near θ).card : ℝ) ≤ p * tot := fun θ hθ => by
      have h2 := card_drawSum_le hK θ (far θ) (fun i hi => (mem_filter.1 hi).2) D 0
      simp only [zero_add] at h2
      refine h2.trans ?_
      have h3 : (((Fintype.card ι : ℝ) - (far θ).card) * K) ^ D + ((Fintype.card ι : ℝ) * K) ^ D / K =
          ((1 - ((far θ).card : ℝ) / Fintype.card ι) ^ D + 1 / K) * tot := by
        rw [htot, add_mul, ← mul_pow]
        congr 2
        · field_simp
        · ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (hp _ hθ) htot0.le
    let T' := univ.filter fun θ : ι → ZMod Θ => g < 2 * (far θ).card + 1
    have h2 : (univ : Finset (J → Fin D → ι × Fin K)) ⊆ T'.biUnion fun θ =>
        univ.filter fun w => t₀ ≤ (univ.filter fun j => w j ∈ near θ).card := by
      intro w _
      obtain ⟨θ, h3, h4⟩ := hcon w
      exact mem_biUnion.2 ⟨θ, mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩⟩
    have h3 : tot ^ Fintype.card J * 2 ^ t₀ ≤ (Θ : ℝ) ^ Fintype.card ι * ((1 + p) ^ Fintype.card J * tot ^ Fintype.card J) := by
      calc tot ^ Fintype.card J * 2 ^ t₀ = ((univ : Finset (J → Fin D → ι × Fin K)).card : ℝ) * 2 ^ t₀ := by
            rw [card_univ, Fintype.card_fun]; push_cast; rfl
        _ ≤ ((∑ θ ∈ T', (univ.filter fun w : J → Fin D → ι × Fin K =>
              t₀ ≤ (univ.filter fun j => w j ∈ near θ).card).card : ℕ) : ℝ) * 2 ^ t₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card h2).trans card_biUnion_le)) (by positivity)
        _ ≤ ∑ _θ ∈ T', ((1 + p) ^ Fintype.card J * tot ^ Fintype.card J) := by
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun θ hθ => (card_many_le (near θ) t₀).trans ?_
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := h1 θ (mem_filter.1 hθ).2
            change tot + _ ≤ _
            linarith
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ ?_
            · have : T'.card ≤ Θ ^ Fintype.card ι := by
                refine (card_le_univ _).trans (le_of_eq ?_)
                rw [Fintype.card_fun, ZMod.card]
              exact_mod_cast this
            · have hp0 : 0 ≤ 1 + p := by
                by_contra hneg
                have h5 := hp univ (by
                  by_contra h6
                  rw [card_univ] at h6
                  -- if `g` is that large, no vector is tested and the cover is empty
                  have h7 : T' = ∅ := by
                    refine filter_eq_empty_iff.2 fun θ _ h8 => h6 (h8.trans_le ?_)
                    have := card_le_univ (far θ); omega
                  rw [h7, biUnion_empty] at h2
                  have : Nonempty ι := Fintype.card_pos_iff.1 hι
                  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
                  exact absurd (h2 (mem_univ (fun _ _ => Classical.arbitrary _))) (notMem_empty _))
                rw [card_univ, div_self hι'.ne', sub_self] at h5
                have : (0 : ℝ) ≤ 0 ^ D := by positivity
                have : (0 : ℝ) < 1 / K := by positivity
                linarith
              positivity
    have h4 : 0 < tot ^ Fintype.card J := by positivity
    nlinarith
  -- set the rows of large sum to zero
  let A₀ := drawMatrix w
  let heavy : Finset ι := univ.filter fun i => ρ < ∑ j, A₀ i j
  have hheavy : 2 * heavy.card < g := by
    have h1 : heavy.card * (ρ + 1) ≤ D * K * Fintype.card J := by
      calc heavy.card * (ρ + 1) = ∑ _i ∈ heavy, (ρ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ heavy, ∑ j, A₀ i j := Finset.sum_le_sum fun i hi => (mem_filter.1 hi).2
        _ ≤ ∑ i, ∑ j, A₀ i j := Finset.sum_le_sum_of_subset (subset_univ _)
        _ = ∑ j, ∑ i, A₀ i j := Finset.sum_comm
        _ ≤ ∑ _j : J, D * K := Finset.sum_le_sum fun j _ => sum_drawMatrix_le w j
        _ = _ := by rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
    by_contra h2
    have h3 : g * (ρ + 1) ≤ 2 * heavy.card * (ρ + 1) := Nat.mul_le_mul_right _ (not_lt.1 h2)
    have h4 : 2 * heavy.card * (ρ + 1) = 2 * (heavy.card * (ρ + 1)) := by ring
    omega
  refine ⟨fun i j => if i ∈ heavy then 0 else A₀ i j, fun j => ?_, fun i => ?_, fun θ hθ => ?_⟩
  · exact (Finset.sum_le_sum fun i _ => by dsimp only; split <;> [exact Nat.zero_le _; exact le_rfl]).trans (sum_drawMatrix_le w j)
  · by_cases h : i ∈ heavy
    · simp [h]
    · simp only [h, ite_false]
      exact not_lt.1 fun h' => h (mem_filter.2 ⟨mem_univ _, h'⟩)
  · let θ' : ι → ZMod Θ := fun i => if i ∈ heavy then 0 else θ i
    have h1 : ∀ j, ∑ i, (((if i ∈ heavy then 0 else A₀ i j : ℕ)) : ZMod Θ) * θ i = drawSum (w j) θ' := fun j => by
      rw [← sum_drawMatrix_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ heavy <;> simp [θ', h, A₀]
    simp only [h1]
    have h2 : far θ ⊆ far θ' ∪ heavy := fun i hi => by
      by_cases h : i ∈ heavy
      · exact mem_union_right _ h
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        simp only [θ', h, ite_false]
        exact (mem_filter.1 hi).2
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := hw θ' (by change g ≤ (far θ).card at hθ; omega)
    simpa [near] using h4

end Matrix

end ConsistentRankingLawsEveryFixedFractionBelowOne
