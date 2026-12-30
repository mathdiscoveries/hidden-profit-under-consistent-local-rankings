/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Gluing
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Order.SuccPred.Fin

/-!
# Pair probabilities, levels and sizes

The pair probabilities of a consistent model, on quoted and unquoted pairs, and their triangle inequality at level
three. Every market has a consistent model at level two. The number `G*(n, k)` does not increase with `k` and does
not decrease with `n`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Pair probabilities -/

section PairProb

variable {n k : ℕ} {M : Market n} (N : ConsistentModel k M) (hk : 2 ≤ k)

/-- The probability that `i` finishes above `j` in a consistent model, for any two names. -/
def pairProb (i j : Fin n) : ℝ :=
  ((N.law {i, j} (card_le_two.trans hk)).toOuterMeasure
    {R | R.above ⟨i, mem_insert_self i _⟩ ⟨j, mem_insert_of_mem (mem_singleton_self j)⟩}).toReal

/-- Every law of the model that contains both names gives the same probability. -/
theorem pairProb_eq (A : Finset (Fin n)) (hA : A.card ≤ k) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    pairProb N hk i j = ((N.law A hA).toOuterMeasure {R | R.above ⟨i, hi⟩ ⟨j, hj⟩}).toReal := by
  have hsub : ({i, j} : Finset (Fin n)) ⊆ A := insert_subset hi (singleton_subset_iff.2 hj)
  rw [pairProb, ← N.law_restrict A {i, j} hA hsub, PMF.toOuterMeasure_map_apply]
  rfl

theorem pairProb_quoted {i j : Fin n} (h : s(i, j) ∈ M.quoted) : pairProb N hk i j = M.price i j :=
  N.law_above {i, j} _ ⟨i, _⟩ ⟨j, _⟩ h

theorem pairProb_nonneg (i j : Fin n) : 0 ≤ pairProb N hk i j := ENNReal.toReal_nonneg

theorem pairProb_swap {i j : Fin n} (hij : i ≠ j) : pairProb N hk j i = 1 - pairProb N hk i j := by
  rw [pairProb_eq N hk {i, j} (card_le_two.trans hk) (mem_insert_of_mem (mem_singleton_self j))
    (mem_insert_self i _), pairProb, prob_above, prob_above]
  simp only [Ranking.indicator_swap _ (show (⟨i, mem_insert_self i _⟩ : ({i, j} : Finset (Fin n))) ≠
    ⟨j, mem_insert_of_mem (mem_singleton_self j)⟩ from fun h => hij (congrArg (fun a => a.1) h)),
    mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_law]

theorem pairProb_le_one {i j : Fin n} (hij : i ≠ j) : pairProb N hk i j ≤ 1 := by
  have := pairProb_swap N hk hij
  linarith [pairProb_nonneg N hk j i]

/-- If `i` finishes above `l`, then `i` finishes above `j` or `j` finishes above `l`. -/
theorem pairProb_triangle (hk3 : 3 ≤ k) (i j l : Fin n) (hij : i ≠ j) :
    pairProb N hk i l ≤ pairProb N hk i j + pairProb N hk j l := by
  have hc : ({i, j, l} : Finset (Fin n)).card ≤ k := card_le_three.trans hk3
  have hi : i ∈ ({i, j, l} : Finset (Fin n)) := by simp
  have hj : j ∈ ({i, j, l} : Finset (Fin n)) := by simp
  have hl : l ∈ ({i, j, l} : Finset (Fin n)) := by simp
  rw [pairProb_eq N hk _ hc hi hl, pairProb_eq N hk _ hc hi hj, pairProb_eq N hk _ hc hj hl, prob_above,
    prob_above, prob_above, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h1 : R.above ⟨i, hi⟩ ⟨j, hj⟩
  · rw [Ranking.indicator_of_above h1]
    linarith [R.indicator_le_one ⟨i, hi⟩ ⟨l, hl⟩, R.indicator_nonneg ⟨j, hj⟩ ⟨l, hl⟩]
  · by_cases h2 : R.above ⟨j, hj⟩ ⟨l, hl⟩
    · rw [Ranking.indicator_of_above h2]
      linarith [R.indicator_le_one ⟨i, hi⟩ ⟨l, hl⟩, R.indicator_nonneg ⟨i, hi⟩ ⟨j, hj⟩]
    · have h3 : ¬ R.above ⟨i, hi⟩ ⟨l, hl⟩ := fun h3 => by
        have h4 := (R.above_swap (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
          fun h => hij (congrArg (fun a => a.1) h)).2 h1
        exact h2 (R.trans h4 h3)
      rw [Ranking.indicator_of_not_above h1, Ranking.indicator_of_not_above h2,
        Ranking.indicator_of_not_above h3, add_zero]

end PairProb

/-! ## Level two -/

theorem Ranking.subsingleton_of_card_le_one {n : ℕ} {B : Finset (Fin n)} (hB : B.card ≤ 1) :
    Subsingleton (Ranking B) := ⟨fun R S => Ranking.ext_above fun i j => by
  have h : i = j := Subtype.ext (card_le_one.1 hB i.1 i.2 j.1 j.2)
  subst h
  exact ⟨fun h => absurd h (R.irrefl i), fun h => absurd h (S.irrefl i)⟩⟩

theorem pmf_eq_of_subsingleton.{u} {α : Type u} [Subsingleton α] (μ ν : PMF α) : μ = ν := by
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have : Unique α := ⟨⟨a⟩, fun b => Subsingleton.elim b a⟩
  refine PMF.ext fun b => ?_
  have h1 := μ.tsum_coe
  have h2 := ν.tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at h1 h2
  rw [Subsingleton.elim b default, h1, h2]

/-- The two names of a quoted pair `A`, smaller index first. -/
def IsQuotedPair {n : ℕ} (M : Market n) (A : Finset (Fin n)) (e : Fin n × Fin n) : Prop :=
  e.1 < e.2 ∧ A = {e.1, e.2} ∧ s(e.1, e.2) ∈ M.quoted

theorem IsQuotedPair.unique {n : ℕ} {M : Market n} {A : Finset (Fin n)} {e f : Fin n × Fin n}
    (he : IsQuotedPair M A e) (hf : IsQuotedPair M A f) : e = f := by
  have h1 : e.1 ∈ ({f.1, f.2} : Finset (Fin n)) := hf.2.1 ▸ he.2.1 ▸ mem_insert_self _ _
  have h2 : e.2 ∈ ({f.1, f.2} : Finset (Fin n)) := hf.2.1 ▸ he.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
  have h3 := he.1
  have h4 := hf.1
  rw [mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) h3.ne
  · exact Prod.ext h1 h2
  · rw [h1, h2] at h3; exact absurd h3 h4.not_gt
  · exact absurd (h1.trans h2.symm) h3.ne

open Classical in
/-- The law on the rankings of all names whose restriction serves the set `A`. -/
def pairLaw {n : ℕ} (M : Market n) (A : Finset (Fin n)) : PMF (Ranking (Fin n)) :=
  if h : ∃ e, IsQuotedPair M A e then
    tiltLaw n (M.price h.choose.1 h.choose.2) (M.price_pos _ _ h.choose_spec.2.2)
      (M.price_lt_one _ _ h.choose_spec.2.2)
  else tiltLaw n (1 / 2) (by norm_num) (by norm_num)

theorem pairLaw_above {n : ℕ} (M : Market n) (A : Finset (Fin n)) {i j : Fin n} (hij : i < j) (hA : A = {i, j})
    (h : s(i, j) ∈ M.quoted) : ((pairLaw M A).toOuterMeasure {R | R.above i j}).toReal = M.price i j := by
  have he : IsQuotedPair M A (i, j) := ⟨hij, hA, h⟩
  have h1 : ∃ e, IsQuotedPair M A e := ⟨_, he⟩
  have h2 : h1.choose = (i, j) := h1.choose_spec.unique he
  rw [pairLaw, dite_eq_left h1, tiltLaw_above _ _ _ hij.ne, ite_eq_left hij, h2]

/-- Every market has a consistent model at level two. -/
theorem consistentModel_two {n : ℕ} (M : Market n) : Nonempty (ConsistentModel 2 M) := by
  refine ⟨⟨fun A _ => (pairLaw M A).map (Ranking.toSubset A), ?_, ?_⟩⟩
  · intro A hA i j hij
    have hne : i.1 ≠ j.1 := fun h' => M.distinct _ hij (by simpa using h')
    have hAe : A = {i.1, j.1} := (eq_of_subset_of_card_le
      (insert_subset i.2 (singleton_subset_iff.2 j.2)) (by rw [card_pair hne]; exact hA)).symm
    rw [PMF.toOuterMeasure_map_apply]
    change ((pairLaw M A).toOuterMeasure {R | R.above i.1 j.1}).toReal = _
    rcases lt_or_gt_of_ne hne with h | h
    · exact pairLaw_above M A h hAe hij
    · have hji : s(j.1, i.1) ∈ M.quoted := by rwa [Sym2.eq_swap]
      have h1 := pairLaw_above M A h (hAe.trans (pair_comm _ _)) hji
      rw [prob_above] at h1 ⊢
      simp only [Ranking.indicator_swap _ hne.symm, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_law, h1]
      exact (M.price_swap _ _ hji).symm
  · intro A B hA hBA
    rcases eq_or_ne B A with rfl | hne
    · rw [PMF.map_comp]; rfl
    · have h1 : B.card ≤ 1 := by
        have := card_lt_card (hBA.ssubset_of_ne hne); omega
      have := Ranking.subsingleton_of_card_le_one h1
      exact pmf_eq_of_subsingleton _ _

/-! ## Monotonicity -/

/-- A consistent model at a higher level is one at every lower level. -/
def ConsistentModel.lower {n k l : ℕ} {M : Market n} (h : k ≤ l) (N : ConsistentModel l M) : ConsistentModel k M where
  law A hA := N.law A (hA.trans h)
  law_above A hA := N.law_above A (hA.trans h)
  law_restrict A B hA hBA := N.law_restrict A B (hA.trans h) hBA

theorem GStar_anti {n k l : ℕ} (h : k ≤ l) : GStar n l ≤ GStar n k := by
  refine Real.sSup_le ?_ (GStar_nonneg n k)
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  exact le_csSup (bddAbove_guaranteedProfits n k) ⟨M, ⟨N.lower h⟩, x, hx, rfl⟩

/-- A market with a `k`-consistent model and a portfolio of size one with a profit of at least `m` in every ranking show
`m ≤ G*(n, k)`. -/
theorem le_GStar {n k : ℕ} (M : Market n) (N : Nonempty (ConsistentModel k M)) (x : Portfolio n) (hx : x.size M = 1)
    {m : ℝ} (h : ∀ R, m ≤ x.profit M R) : m ≤ GStar n k :=
  (le_ciInf h).trans (le_csSup (bddAbove_guaranteedProfits n k) ⟨M, N, x, hx, rfl⟩)

section Enlarge

variable {n m : ℕ} (hnm : n ≤ m)

/-- The names of `B` among the first `n`. -/
def smallPart (B : Finset (Fin m)) : Finset (Fin n) := univ.filter fun i => Fin.castLE hnm i ∈ B

theorem card_smallPart_le (B : Finset (Fin m)) : (smallPart hnm B).card ≤ B.card :=
  card_le_card_of_injOn (Fin.castLE hnm) (fun _ hi => (mem_filter.1 hi).2) (Fin.castLE_injective hnm).injOn

theorem mem_smallPart {B : Finset (Fin m)} (i : B) (h : i.1.1 < n) : (⟨i.1.1, h⟩ : Fin n) ∈ smallPart hnm B :=
  mem_filter.2 ⟨mem_univ _, i.2⟩

/-- The new names finish below all old ones, in the order of their indices. -/
def Ranking.enlarge (B : Finset (Fin m)) (R : Ranking (smallPart hnm B)) : Ranking B where
  above i j := if hi : i.1.1 < n then
      if hj : j.1.1 < n then R.above ⟨⟨i.1.1, hi⟩, mem_smallPart hnm i hi⟩ ⟨⟨j.1.1, hj⟩, mem_smallPart hnm j hj⟩
      else True
    else i.1.1 < j.1.1
  isStrictTotalOrder :=
    { irrefl := fun i => by
        by_cases hi : i.1.1 < n
        · simp only [hi, dite_true]; exact R.irrefl _
        · simp [hi]
      trans := fun i j l => by
        by_cases hi : i.1.1 < n <;> by_cases hj : j.1.1 < n <;> by_cases hl : l.1.1 < n <;>
          simp only [hi, hj, hl, dite_true, dite_false, forall_true_left, implies_true]
        · exact fun h1 h2 => R.trans h1 h2
        all_goals omega
      trichotomous := fun i j h1 h2 => by
        by_cases hi : i.1.1 < n <;> by_cases hj : j.1.1 < n
        · simp only [hi, hj, dite_true] at h1 h2
          have h3 := R.isStrictTotalOrder.trichotomous _ _ h1 h2
          exact Subtype.ext (Fin.ext (congrArg (fun a => a.1.1) h3))
        · simp [hi, hj] at h1
        · simp [hi, hj] at h2
        · simp only [hi, hj, dite_false] at h1 h2
          exact Subtype.ext (Fin.ext (le_antisymm (not_lt.1 h2) (not_lt.1 h1))) }

open Classical in
/-- The market with additional names and no new quotes. -/
def Market.enlarge (M : Market n) : Market m where
  quoted := M.quoted.image (Sym2.map (Fin.castLE hnm))
  price i j := if h : i.1 < n ∧ j.1 < n then M.price ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 1 / 2
  distinct := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact fun h => M.distinct f hf ((Sym2.isDiag_map (Fin.castLE_injective hnm)).1 h)
  price_pos i j h := by
    split
    · rename_i h'
      refine M.price_pos _ _ ?_
      obtain ⟨f, hf, h2⟩ := mem_image.1 h
      rwa [Sym2.map.injective (Fin.castLE_injective hnm)
        (show Sym2.map (Fin.castLE hnm) s(⟨i.1, h'.1⟩, ⟨j.1, h'.2⟩) = Sym2.map (Fin.castLE hnm) f from h2.symm ▸ rfl)]
    · norm_num
  price_lt_one i j h := by
    split
    · rename_i h'
      refine M.price_lt_one _ _ ?_
      obtain ⟨f, hf, h2⟩ := mem_image.1 h
      rwa [Sym2.map.injective (Fin.castLE_injective hnm)
        (show Sym2.map (Fin.castLE hnm) s(⟨i.1, h'.1⟩, ⟨j.1, h'.2⟩) = Sym2.map (Fin.castLE hnm) f from h2.symm ▸ rfl)]
    · norm_num
  price_swap i j h := by
    by_cases h' : i.1 < n ∧ j.1 < n
    · rw [dite_eq_left h', dite_eq_left h'.symm]
      refine M.price_swap _ _ ?_
      obtain ⟨f, hf, h2⟩ := mem_image.1 h
      rwa [Sym2.map.injective (Fin.castLE_injective hnm)
        (show Sym2.map (Fin.castLE hnm) s(⟨i.1, h'.1⟩, ⟨j.1, h'.2⟩) = Sym2.map (Fin.castLE hnm) f from h2.symm ▸ rfl)]
    · rw [dite_eq_right h', dite_eq_right fun h2 => h' h2.symm]; norm_num

theorem mem_enlarge_quoted (M : Market n) {i j : Fin m} :
    s(i, j) ∈ (M.enlarge hnm).quoted ↔ ∃ (hi : i.1 < n) (hj : j.1 < n), s(⟨i.1, hi⟩, ⟨j.1, hj⟩) ∈ M.quoted := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf, h2⟩ := mem_image.1 h
    induction f with | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a.2, b.2, hf⟩
    · exact ⟨b.2, a.2, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨hi, hj, h⟩
    exact mem_image.2 ⟨_, h, rfl⟩

/-- The enlarged model puts the new names at the bottom. -/
def ConsistentModel.enlarge {k : ℕ} {M : Market n} (N : ConsistentModel k M) :
    ConsistentModel k (M.enlarge hnm) where
  law B hB := (N.law (smallPart hnm B) ((card_smallPart_le hnm B).trans hB)).map (Ranking.enlarge hnm B)
  law_above B hB i j h := by
    obtain ⟨hi, hj, h1⟩ := (mem_enlarge_quoted hnm M).1 h
    rw [PMF.toOuterMeasure_map_apply]
    have h2 := N.law_above (smallPart hnm B) ((card_smallPart_le hnm B).trans hB)
      ⟨⟨i.1.1, hi⟩, mem_smallPart hnm i hi⟩ ⟨⟨j.1.1, hj⟩, mem_smallPart hnm j hj⟩ h1
    have h3 : (M.enlarge hnm).price i.1 j.1 = M.price ⟨i.1.1, hi⟩ ⟨j.1.1, hj⟩ := dite_eq_left ⟨hi, hj⟩
    rw [h3, ← h2]
    congr 2
    ext R
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ranking.enlarge, hi, hj, dite_true]
  law_restrict B D hB hDB := by
    have hsub : smallPart hnm D ⊆ smallPart hnm B := fun i hi =>
      mem_filter.2 ⟨mem_univ _, hDB (mem_filter.1 hi).2⟩
    rw [← N.law_restrict (smallPart hnm B) (smallPart hnm D) ((card_smallPart_le hnm B).trans hB) hsub,
      PMF.map_comp, PMF.map_comp]
    rfl

/-- The portfolio with no position in the new names. -/
def Portfolio.enlarge (x : Portfolio n) : Portfolio m where
  position i j := if h : i.1 < n ∧ j.1 < n then x.position ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0
  antisymm i j := by
    by_cases h' : i.1 < n ∧ j.1 < n
    · rw [dite_eq_left h', dite_eq_left h'.symm]; exact x.antisymm _ _
    · rw [dite_eq_right h', dite_eq_right fun h2 => h' h2.symm, neg_zero]

theorem sum_enlarge_pairs (M : Market n) (f : Fin m × Fin m → ℝ) :
    ∑ e ∈ (M.enlarge hnm).pairs, f e = ∑ e ∈ M.pairs, f (Fin.castLE hnm e.1, Fin.castLE hnm e.2) := by
  classical
  have h : (M.enlarge hnm).pairs = M.pairs.image fun e => (Fin.castLE hnm e.1, Fin.castLE hnm e.2) := by
    ext ⟨a, b⟩
    simp only [Market.pairs, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, h⟩
      obtain ⟨ha, hb, h1⟩ := (mem_enlarge_quoted hnm M).1 h
      exact ⟨(⟨a.1, ha⟩, ⟨b.1, hb⟩), ⟨hab, h1⟩, rfl, rfl⟩
    · rintro ⟨e, ⟨he, h1⟩, rfl, rfl⟩
      exact ⟨he, (mem_enlarge_quoted hnm M).2 ⟨e.1.2, e.2.2, h1⟩⟩
  rw [h, Finset.sum_image]
  intro e _ f _ hef
  rw [Prod.mk.injEq] at hef
  exact Prod.ext (Fin.castLE_injective hnm hef.1) (Fin.castLE_injective hnm hef.2)

include hnm in
theorem GStar_mono {k : ℕ} : GStar n k ≤ GStar m k := by
  refine Real.sSup_le ?_ (GStar_nonneg m k)
  rintro p ⟨M, ⟨N⟩, x, hx, rfl⟩
  refine le_GStar (M.enlarge hnm) ⟨N.enlarge hnm⟩ x.enlarge ?_ fun R => ?_
  · rw [← hx, Portfolio.size, sum_enlarge_pairs, Portfolio.size]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Portfolio.enlarge]
  · let R' : Ranking (Fin n) :=
      { above := fun i j => R.above (Fin.castLE hnm i) (Fin.castLE hnm j)
        isStrictTotalOrder :=
          { irrefl := fun i => R.isStrictTotalOrder.irrefl _
            trans := fun i j k => R.isStrictTotalOrder.trans _ _ _
            trichotomous := fun i j h1 h2 =>
              Fin.castLE_injective hnm (R.isStrictTotalOrder.trichotomous _ _ h1 h2) } }
    refine (ciInf_le (Set.finite_range _).bddBelow R').trans (le_of_eq ?_)
    rw [Portfolio.profit, Portfolio.profit, sum_enlarge_pairs]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Portfolio.enlarge, Market.enlarge, Fin.val_castLE, Fin.is_lt, and_self, dite_true, Fin.eta]
    rfl

end Enlarge

end ConsistentRankingLawsEveryFixedFractionBelowOne
