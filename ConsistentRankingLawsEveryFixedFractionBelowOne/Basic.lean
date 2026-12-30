/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# First facts on rankings and laws

The rankings of `n` names correspond to the `n!` permutations. The probability that one name finishes above another is
the mean of the indicator.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne

open Finset

/-! ## Rankings -/

theorem Ranking.ext_above.{u} {α : Type u} {R S : Ranking α} (h : ∀ i j, R.above i j ↔ S.above i j) : R = S := by
  obtain ⟨r, hr⟩ := R
  obtain ⟨s, hs⟩ := S
  have : r = s := funext fun i => funext fun j => propext (h i j)
  subst this
  rfl

instance Ranking.instFinite.{u} {α : Type u} [Finite α] : Finite (Ranking α) :=
  Finite.of_injective (fun R : Ranking α => R.above) fun _ _ h => ext_above fun i j =>
    iff_of_eq (congrFun (congrFun h i) j)

instance Ranking.instFintype.{u} {α : Type u} [Finite α] : Fintype (Ranking α) := Fintype.ofFinite _

theorem Ranking.irrefl.{u} {α : Type u} (R : Ranking α) (i : α) : ¬ R.above i i :=
  R.isStrictTotalOrder.irrefl i

theorem Ranking.trans.{u} {α : Type u} (R : Ranking α) {i j k : α} (h : R.above i j) (h' : R.above j k) :
    R.above i k := R.isStrictTotalOrder.trans i j k h h'

theorem Ranking.above_swap.{u} {α : Type u} (R : Ranking α) {i j : α} (hij : i ≠ j) :
    R.above j i ↔ ¬ R.above i j := by
  have := R.isStrictTotalOrder
  refine ⟨fun h h' => R.irrefl _ (R.trans h h'), fun h => ?_⟩
  rcases trichotomous_of R.above i j with h' | h' | h'
  · exact absurd h' h
  · exact absurd h' hij
  · exact h'

/-- The ranking in which `i` finishes above `j` if `σ i < σ j`, so `σ i` is the position of `i`. -/
def Ranking.ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Ranking (Fin n) where
  above i j := σ i < σ j
  isStrictTotalOrder := (inferInstance : IsStrictTotalOrder (Fin n) (· < ·)) |> fun h =>
    { irrefl := fun i => h.irrefl (σ i)
      trans := fun i j k => h.trans (σ i) (σ j) (σ k)
      trichotomous := fun i j h1 h2 => σ.injective (h.trichotomous (σ i) (σ j) h1 h2) }

/-- Stated for a type without an order of its own, so that the order given by the ranking is the only one. -/
theorem Ranking.exists_positions.{u} {α : Type u} [Fintype α] {n : ℕ} (h : Fintype.card α = n) (R : Ranking α) :
    ∃ e : α ≃ Fin n, ∀ i j, R.above i j ↔ e i < e j := by
  classical
  have := R.isStrictTotalOrder
  let _ : LinearOrder α := linearOrderOfSTO R.above
  let e := (Fintype.orderIsoFinOfCardEq α h).symm
  exact ⟨e.toEquiv, fun i j => (e.lt_iff_lt (x := i) (y := j)).symm⟩

/-- Every ranking comes from exactly one assignment of positions. -/
theorem Ranking.ofPerm_bijective (n : ℕ) : Function.Bijective (Ranking.ofPerm (n := n)) := by
  constructor
  · intro σ τ h
    have h' : ∀ i j, σ i < σ j ↔ τ i < τ j := fun i j =>
      iff_of_eq (congrFun (congrFun (congrArg Ranking.above h) i) j)
    let e : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective (fun i => τ (σ.symm i))
      (fun i j hij => (h' _ _).1 (by simpa using hij)) (τ.surjective.comp σ.symm.surjective)
    ext i
    have h1 : e (σ i) = σ i := by rw [Subsingleton.elim e (OrderIso.refl _)]; rfl
    have h2 : e (σ i) = τ i := (show e (σ i) = τ (σ.symm (σ i)) from rfl).trans (by simp)
    rw [← h1, h2]
  · intro R
    obtain ⟨e, he⟩ := R.exists_positions (Fintype.card_fin n)
    exact ⟨e, ext_above fun i j => (he i j).symm⟩

theorem Ranking.card (n : ℕ) : Nat.card (Ranking (Fin n)) = n.factorial := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (Ranking.ofPerm_bijective n)), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

instance Ranking.instNonempty {n : ℕ} : Nonempty (Ranking (Fin n)) := ⟨Ranking.ofPerm (Equiv.refl _)⟩

theorem Ranking.indicator_of_above.{u} {α : Type u} {R : Ranking α} {i j : α} (h : R.above i j) :
    R.indicator i j = 1 := ite_eq_left h

theorem Ranking.indicator_of_not_above.{u} {α : Type u} {R : Ranking α} {i j : α} (h : ¬ R.above i j) :
    R.indicator i j = 0 := ite_eq_right h

theorem Ranking.indicator_nonneg.{u} {α : Type u} (R : Ranking α) (i j : α) : 0 ≤ R.indicator i j := by
  unfold Ranking.indicator; split <;> norm_num

theorem Ranking.indicator_le_one.{u} {α : Type u} (R : Ranking α) (i j : α) : R.indicator i j ≤ 1 := by
  unfold Ranking.indicator; split <;> norm_num

theorem Ranking.indicator_swap.{u} {α : Type u} (R : Ranking α) {i j : α} (h : i ≠ j) :
    R.indicator j i = 1 - R.indicator i j := by
  by_cases h' : R.above i j
  · rw [indicator_of_above h', indicator_of_not_above fun h2 => (R.above_swap h).1 h2 h', sub_self]
  · rw [indicator_of_not_above h', indicator_of_above ((R.above_swap h).2 h'), sub_zero]

/-! ## Probability laws -/

/-- The law with the given real weights. -/
def lawOfWeights.{u} {α : Type u} [Fintype α] (w : α → ℝ) (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a, h1, ENNReal.ofReal_one])

theorem sum_toReal_law.{u} {α : Type u} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => μ.apply_ne_top a, ← tsum_fintype (L := .unconditional _), μ.tsum_coe,
    ENNReal.toReal_one]

/-- The probability that `i` finishes above `j`, written as the mean of `[i ≺ j]`. -/
theorem prob_above.{u} {α : Type u} [Finite α] (μ : PMF (Ranking α)) (i j : α) :
    (μ.toOuterMeasure {R | R.above i j}).toReal = ∑ R, (μ R).toReal * R.indicator i j := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun R _ =>
    ne_top_of_le_ne_top (μ.apply_ne_top R) (Set.indicator_apply_le fun _ => le_rfl)]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : R.above i j
  · rw [Set.indicator_of_mem (show R ∈ {R : Ranking α | R.above i j} from h), Ranking.indicator_of_above h, mul_one]
  · rw [Set.indicator_of_notMem (show R ∉ {R : Ranking α | R.above i j} from h),
      Ranking.indicator_of_not_above h, mul_zero, ENNReal.toReal_zero]

end ConsistentRankingLawsEveryFixedFractionBelowOne
