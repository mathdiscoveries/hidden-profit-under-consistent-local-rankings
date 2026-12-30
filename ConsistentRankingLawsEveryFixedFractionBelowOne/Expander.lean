/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Groups of six indices that expand

There are `6 G` indices, written as pairs of a block and a slot. Each of 24 permutations of the indices moves the blocks to
`G` groups of six indices. For a suitable choice of the permutations every small family of groups covers more than four
times as many indices as it has groups.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Counting permutations -/

section Count

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The permutations that send `A` into `T`. -/
def permsInto (A T : Finset V) : Finset (Equiv.Perm V) := univ.filter fun σ => ∀ a ∈ A, σ a ∈ T

theorem card_permsInto_insert (A T : Finset V) {x : V} (hx : x ∉ A) :
    (Fintype.card V - A.card) * (permsInto (insert x A) T).card = (T.card - A.card) * (permsInto A T).card := by
  have h1 : ∀ y ∈ Aᶜ, ((permsInto A T).filter fun σ => σ y ∈ T).card = (permsInto (insert x A) T).card := by
    intro y hy
    rw [mem_compl] at hy
    have hfix : ∀ a ∈ A, Equiv.swap x y a = a := fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) fun h => hy (h ▸ ha)
    refine Finset.card_nbij' (fun σ => (Equiv.swap x y).trans σ) (fun σ => (Equiv.swap x y).trans σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [permsInto, mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · simpa using hσ.2
      · simpa [hfix a ha] using hσ.1 a ha
    · intro σ hσ
      simp only [permsInto, mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
      refine ⟨fun a ha => ?_, by simpa using hσ x (mem_insert_self _ _)⟩
      simpa [hfix a ha] using hσ a (mem_insert_of_mem ha)
    · intro σ _; ext; simp
    · intro σ _; ext; simp
  have h2 : ∀ σ ∈ permsInto A T, (Aᶜ.filter fun y => σ y ∈ T).card = T.card - A.card := by
    intro σ hσ
    have h3 : (Aᶜ.filter fun y => σ y ∈ T) = (T \ A.image σ).map σ.symm.toEmbedding := by
      ext y
      simp only [mem_filter, mem_compl, mem_map, mem_sdiff, mem_image, not_exists, not_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨h4, h5⟩
        exact ⟨σ y, ⟨h5, fun a ha h => h4 (σ.injective h ▸ ha)⟩, by simp⟩
      · rintro ⟨z, ⟨h4, h5⟩, rfl⟩
        exact ⟨fun h => h5 _ h (by simp), by simpa using h4⟩
    have h4 : A.image σ ⊆ T := fun z hz => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hσ).2 a ha
    rw [h3, card_map, card_sdiff_of_subset h4, card_image_of_injective _ σ.injective]
  have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Aᶜ) (t := permsInto A T)
    (fun y σ => σ y ∈ T)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h3
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, card_compl, smul_eq_mul,
    smul_eq_mul] at h3
  rw [h3, mul_comm]

/-- The chance that a random permutation sends `A` into `T` is at most the power of the density of `T`. -/
theorem card_permsInto_le (A T : Finset V) :
    ((permsInto A T).card : ℝ) ≤ ((T.card : ℝ) / Fintype.card V) ^ A.card * (Fintype.card V).factorial := by
  induction A using Finset.induction_on with
  | empty => simp [permsInto, Fintype.card_perm]
  | insert x A hx ih =>
    have h1 := card_permsInto_insert A T hx
    have hlt : A.card < Fintype.card V := by
      rw [← card_univ]; exact card_lt_card ⟨subset_univ _, fun h => hx (h (mem_univ x))⟩
    have hTV : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
    have h2 : (((Fintype.card V : ℝ) - A.card)) * (permsInto (insert x A) T).card ≤
        ((T.card : ℝ) / Fintype.card V) * ((Fintype.card V : ℝ) - A.card) * (permsInto A T).card := by
      have h3 := congrArg (Nat.cast (R := ℝ)) h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le] at h3
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Nat.zero_le _).trans_lt hlt
      by_cases h4 : A.card ≤ T.card
      · rw [Nat.cast_sub h4, div_mul_eq_mul_div, le_div_iff₀ hV]
        nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
      · rw [Nat.sub_eq_zero_of_le (not_le.1 h4).le, Nat.cast_zero]
        have : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hlt.le
        exact mul_nonneg (by positivity) (by linarith)
    have h5 : (0 : ℝ) < (Fintype.card V : ℝ) - A.card := by
      have : (A.card : ℝ) < Fintype.card V := by exact_mod_cast hlt
      linarith
    rw [card_insert_of_notMem hx, pow_succ]
    calc ((permsInto (insert x A) T).card : ℝ) ≤ ((T.card : ℝ) / Fintype.card V) * (permsInto A T).card := by
          refine le_of_mul_le_mul_left ?_ h5
          linarith
      _ ≤ ((T.card : ℝ) / Fintype.card V) * (((T.card : ℝ) / Fintype.card V) ^ A.card * (Fintype.card V).factorial) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

end Count

/-! ## The union bound -/

/-- A binomial coefficient is at most a power. -/
theorem choose_le_exp_pow (n j : ℕ) (hj : 0 < j) : (n.choose j : ℝ) ≤ ((n : ℝ) / j * Real.exp 1) ^ j := by
  have h1 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j n
  have h2 := Real.pow_div_factorial_le_exp (x := (j : ℝ)) (Nat.cast_nonneg _) j
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [mul_pow, ← Real.exp_nat_mul, mul_one, div_pow]
  calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := h1
    _ = (n : ℝ) ^ j / (j : ℝ) ^ j * ((j : ℝ) ^ j / j.factorial) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- One term of the union bound. -/
theorem union_term_le (N j : ℕ) (hj : 0 < j) (hN : 50000 * j ≤ N) :
    ((4 * N).choose j : ℝ) * (N.choose (4 * j) : ℝ) * ((4 * j : ℕ) / (N : ℝ)) ^ (6 * j) ≤ (1 / 3) ^ j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (50000 : ℝ) * j ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith [mul_pos (by norm_num : (0 : ℝ) < 50000) hj']
  have h1 := choose_le_exp_pow (4 * N) j hj
  have h2 := choose_le_exp_pow N (4 * j) (by omega)
  have he : Real.exp 1 ^ 5 ≤ 3 ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 5
  calc _ ≤ (((4 * N : ℕ) : ℝ) / j * Real.exp 1) ^ j * ((N : ℝ) / ((4 * j : ℕ) : ℝ) * Real.exp 1) ^ (4 * j) *
        (((4 * j : ℕ) : ℝ) / (N : ℝ)) ^ (6 * j) := by gcongr
    _ = (64 * (Real.exp 1 ^ 5) * (j / N)) ^ j := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ (1 / 3) ^ j := by
        refine pow_le_pow_left₀ (by positivity) ?_ j
        have h3 : (j : ℝ) / N ≤ 1 / 50000 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
        calc _ ≤ 64 * 3 ^ 5 * (1 / 50000 : ℝ) := by gcongr
          _ ≤ 1 / 3 := by norm_num

/-- The indices of a group: the images of the six slots of one block under one of the permutations. -/
def groupSet {G : ℕ} (π : Fin 24 → Equiv.Perm (Fin G × Fin 6)) (l : Fin 24 × Fin G) : Finset (Fin G × Fin 6) :=
  univ.image fun i => π l.1 (l.2, i)

/-- The slots of a family of groups that belong to one permutation. -/
def slotsOf {G : ℕ} (Λ : Finset (Fin 24 × Fin G)) (p : Fin 24) : Finset (Fin G × Fin 6) :=
  univ.filter fun v => (p, v.1) ∈ Λ

theorem sum_card_slotsOf {G : ℕ} (Λ : Finset (Fin 24 × Fin G)) : ∑ p, (slotsOf Λ p).card = 6 * Λ.card := by
  have h1 : ∀ p, (slotsOf Λ p).card = 6 * (univ.filter fun g => (p, g) ∈ Λ).card := fun p => by
    have : slotsOf Λ p = (univ.filter fun g => (p, g) ∈ Λ) ×ˢ (univ : Finset (Fin 6)) := by
      ext ⟨g, i⟩; simp [slotsOf]
    rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]
  have h2 : ∑ p, (univ.filter fun g => (p, g) ∈ Λ).card = Λ.card := by
    have h3 : Λ = univ.filter fun l => l ∈ Λ := by ext; simp
    conv_rhs => rw [h3]
    simp only [card_filter]
    exact (Fintype.sum_prod_type' fun p g => if (p, g) ∈ Λ then 1 else 0).symm
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum, h2]

/-- The union bound over all families of `j ≤ 2 r` groups and all sets of `4 j` indices. The sets `slots Λ p` stand for the
slots of the family `Λ` under the permutation `p`. -/
theorem exists_not_into {V Row : Type} [Fintype V] [DecidableEq V] [Fintype Row] (N r : ℕ)
    (hN : 50000 * (2 * r) ≤ N) (hV : Fintype.card V = N) (hR : Fintype.card Row = 4 * N)
    (slots : Finset Row → Fin 24 → Finset V) (hslots : ∀ Λ, ∑ p, (slots Λ p).card = 6 * Λ.card) :
    ∃ π : Fin 24 → Equiv.Perm V, ∀ Λ : Finset Row, Λ.Nonempty → Λ.card ≤ 2 * r → ∀ U : Finset V,
      U.card = 4 * Λ.card → ∃ p, π p ∉ permsInto (slots Λ p) U := by
  classical
  by_contra hcon
  push Not at hcon
  -- the bad choices for one family of groups and one set of indices
  let bad : Finset Row → Finset V → Finset (Fin 24 → Equiv.Perm V) := fun Λ U =>
    Fintype.piFinset fun p => permsInto (slots Λ p) U
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (N.factorial : ℝ) ^ 24 := ⟨_, rfl⟩
  have hF : 0 < w := by rw [hw]; positivity
  have hbad : ∀ Λ U, ((bad Λ U).card : ℝ) ≤ ((U.card : ℝ) / N) ^ (6 * Λ.card) * w := fun Λ U => by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc _ ≤ ∏ p : Fin 24, (((U.card : ℝ) / N) ^ (slots Λ p).card * (N.factorial : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p _ => by
            have := card_permsInto_le (slots Λ p) U
            rwa [hV] at this
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hslots, Finset.prod_const, card_univ,
            Fintype.card_fin, hw]
  have hcover : (univ : Finset (Fin 24 → Equiv.Perm V)) ⊆ (Finset.Icc 1 (2 * r)).biUnion fun j =>
      (powersetCard j univ).biUnion fun Λ => (powersetCard (4 * j) univ).biUnion fun U => bad Λ U := by
    intro π _
    obtain ⟨Λ, hΛ, hle, U, hU, hc⟩ := hcon π
    simp only [mem_biUnion]
    exact ⟨Λ.card, mem_Icc.2 ⟨hΛ.card_pos, hle⟩, Λ, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, U,
      mem_powersetCard.2 ⟨subset_univ _, hU⟩, Fintype.mem_piFinset.2 hc⟩
  have h1 : w ≤ ∑ j ∈ Finset.Icc 1 (2 * r), (1 / 3 : ℝ) ^ j * w := by
    calc w = ((univ : Finset (Fin 24 → Equiv.Perm V)).card : ℝ) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_perm, hV, Fintype.card_fin, hw, Nat.cast_pow]
      _ ≤ ((∑ j ∈ Finset.Icc 1 (2 * r), ∑ Λ ∈ powersetCard j (univ : Finset Row),
            ∑ U ∈ powersetCard (4 * j) (univ : Finset V), (bad Λ U).card : ℕ) : ℝ) :=
          Nat.cast_le.2 ((card_le_card hcover).trans (card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
            card_biUnion_le.trans (Finset.sum_le_sum fun Λ _ => card_biUnion_le))))
      _ ≤ _ := by
          simp only [Nat.cast_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [mem_Icc] at hj
          calc _ ≤ ∑ Λ ∈ powersetCard j (univ : Finset Row), ∑ U ∈ powersetCard (4 * j) (univ : Finset V),
                (((4 * j : ℕ) : ℝ) / N) ^ (6 * j) * w :=
                Finset.sum_le_sum fun Λ hΛ => Finset.sum_le_sum fun U hU => by
                  have := hbad Λ U
                  rwa [(mem_powersetCard.1 hΛ).2, (mem_powersetCard.1 hU).2] at this
            _ = ((4 * N).choose j : ℝ) * (N.choose (4 * j) : ℝ) * ((4 * j : ℕ) / (N : ℝ)) ^ (6 * j) * w := by
                rw [Finset.sum_const, Finset.sum_const, card_powersetCard, card_powersetCard, card_univ, card_univ, hV,
                  hR, nsmul_eq_mul, nsmul_eq_mul]
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (union_term_le N j hj.1 (by omega)) hF.le
  rw [← Finset.sum_mul] at h1
  have h2 : ∑ j ∈ Finset.Icc 1 (2 * r), (1 / 3 : ℝ) ^ j ≤ 1 / 2 := by
    have h3 : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (1 / 3 : ℝ) ^ j = 1 / 2 - 1 / 2 * (1 / 3) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    rw [h3]
    have : (0 : ℝ) ≤ (1 / 3) ^ (2 * r) := by positivity
    linarith
  nlinarith

/-- **Expanding groups.** -/
theorem exists_expander (G r : ℕ) (hr : 50000 * (2 * r) ≤ 6 * G) :
    ∃ π : Fin 24 → Equiv.Perm (Fin G × Fin 6), ∀ Λ : Finset (Fin 24 × Fin G), Λ.Nonempty → Λ.card ≤ 2 * r →
      4 * Λ.card < (Λ.biUnion (groupSet π)).card := by
  have hV : Fintype.card (Fin G × Fin 6) = 6 * G := by simp [mul_comm]
  obtain ⟨π, hπ⟩ := exists_not_into (6 * G) r hr hV
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring) slotsOf sum_card_slotsOf
  refine ⟨π, fun Λ hΛ hle => ?_⟩
  by_contra hc
  have hG : 4 * Λ.card ≤ (univ : Finset (Fin G × Fin 6)).card := by rw [card_univ, hV]; omega
  obtain ⟨U, hU, -, hUc⟩ := Finset.exists_subsuperset_card_eq (subset_univ (Λ.biUnion (groupSet π))) (not_lt.1 hc) hG
  obtain ⟨p, hp⟩ := hπ Λ hΛ hle U hUc
  refine hp (mem_filter.2 ⟨mem_univ _, fun v hv => hU ?_⟩)
  exact mem_biUnion.2 ⟨(p, v.1), (mem_filter.1 hv).2, mem_image.2 ⟨v.2, mem_univ _, rfl⟩⟩

/-! ## Rows with small support -/

section Rows

variable {G q : ℕ} (π : Fin 24 → Equiv.Perm (Fin G × Fin 6))

/-- The transposed incidence matrix: each index gets the sum of the values of its 24 groups. -/
def transposeRows (lam : Fin 24 × Fin G → ZMod q) (v : Fin G × Fin 6) : ZMod q := ∑ p, lam (p, ((π p).symm v).1)

/-- The support of a vector. -/
def suppOf {ι : Type} [Fintype ι] (f : ι → ZMod q) : Finset ι := open Classical in univ.filter fun i => f i ≠ 0

theorem mem_suppOf {ι : Type} [Fintype ι] {f : ι → ZMod q} {i : ι} : i ∈ suppOf f ↔ f i ≠ 0 := by simp [suppOf]

/-- **Expansion on vectors.** A nonzero combination of at most `2 r` rows has more than twice as many nonzero entries. -/
theorem card_supp_transposeRows {r : ℕ} (hπ : ∀ Λ : Finset (Fin 24 × Fin G), Λ.Nonempty → Λ.card ≤ 2 * r →
      4 * Λ.card < (Λ.biUnion (groupSet π)).card) (lam : Fin 24 × Fin G → ZMod q) (h0 : lam ≠ 0)
    (hr : (suppOf lam).card ≤ 2 * r) : 2 * (suppOf lam).card < (suppOf (transposeRows π lam)).card := by
  classical
  have hne : (suppOf lam).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine h0 (funext fun l => ?_)
    by_contra hl
    exact notMem_empty l (h ▸ mem_suppOf.2 hl)
  set Λ := suppOf lam
  let m : Fin G × Fin 6 → ℕ := fun v => (univ.filter fun p => (p, ((π p).symm v).1) ∈ Λ).card
  have hsum : ∑ v, m v = 6 * Λ.card := by
    rw [← sum_card_slotsOf Λ]
    simp only [m, slotsOf, card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Equiv.sum_comp (π p).symm fun v => if (p, v.1) ∈ Λ then 1 else 0
  have hU : ∀ v, v ∈ Λ.biUnion (groupSet π) ↔ 1 ≤ m v := fun v => by
    rw [mem_biUnion, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    constructor
    · rintro ⟨l, hl, hv⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact ⟨l.1, mem_filter.2 ⟨mem_univ _, by simpa using hl⟩⟩
    · rintro ⟨p, hp⟩
      refine ⟨_, (mem_filter.1 hp).2, mem_image.2 ⟨((π p).symm v).2, mem_univ _, ?_⟩⟩
      simp
  have hone : (univ.filter fun v => m v = 1) ⊆ suppOf (transposeRows π lam) := by
    intro v hv
    obtain ⟨p, hp⟩ := card_eq_one.1 (mem_filter.1 hv).2
    have h1 : (p, ((π p).symm v).1) ∈ Λ := by
      have : p ∈ univ.filter fun p => (p, ((π p).symm v).1) ∈ Λ := hp ▸ mem_singleton_self p
      exact (mem_filter.1 this).2
    rw [mem_suppOf, transposeRows, Finset.sum_eq_single p]
    · exact mem_suppOf.1 h1
    · intro p' _ hp'
      by_contra h2
      have : p' ∈ univ.filter fun p => (p, ((π p).symm v).1) ∈ Λ := mem_filter.2 ⟨mem_univ _, mem_suppOf.2 h2⟩
      rw [hp] at this
      exact hp' (mem_singleton.1 this)
    · exact fun h => absurd (mem_univ p) h
  have h3 : 2 * (Λ.biUnion (groupSet π)).card ≤ ∑ v, m v + (univ.filter fun v => m v = 1).card := by
    have h4 : Λ.biUnion (groupSet π) = univ.filter fun v => 1 ≤ m v := by ext v; rw [hU]; simp
    rw [h4, card_filter, card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  have h5 := hπ Λ hne hr
  have h6 := card_le_card hone
  omega

end Rows

end ConsistentRankingLawsEveryFixedFractionBelowOne
