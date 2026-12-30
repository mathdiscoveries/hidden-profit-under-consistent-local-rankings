/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Basic
public import Mathlib.Order.Fin.Basic

/-!
# First facts on models and guaranteed profits

A probability law on the rankings of all names gives a `k`-consistent model for every `k`, and no portfolio has a
positive guaranteed profit at prices that come from such a law. For all `n` and `k` the number `G*(n, k)` lies
between `0` and `1`, and `G*(n, n) = 0`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne

open Finset

/-! ## Models from one law on all names -/

/-- The order that a ranking of all names gives to the names in `A`. -/
def Ranking.toSubset {n : ℕ} (A : Finset (Fin n)) (R : Ranking (Fin n)) : Ranking A where
  above i j := R.above i.1 j.1
  isStrictTotalOrder :=
    { irrefl := fun i => R.isStrictTotalOrder.irrefl i.1
      trans := fun i j k => R.isStrictTotalOrder.trans i.1 j.1 k.1
      trichotomous := fun i j h1 h2 => Subtype.ext (R.isStrictTotalOrder.trichotomous i.1 j.1 h1 h2) }

/-- One law on the rankings of all names that matches the prices has marginals that form a consistent model at every
level. -/
def ConsistentModel.ofLaw {n : ℕ} (k : ℕ) (M : Market n) (μ : PMF (Ranking (Fin n)))
    (h : ∀ i j, s(i, j) ∈ M.quoted → (μ.toOuterMeasure {R | R.above i j}).toReal = M.price i j) :
    ConsistentModel k M where
  law A _ := μ.map (Ranking.toSubset A)
  law_above A _ i j hij := by
    rw [PMF.toOuterMeasure_map_apply]
    exact h i.1 j.1 hij
  law_restrict A B _ hBA := by
    rw [PMF.map_comp]
    rfl

/-- If the prices come from one law on all rankings, the mean profit is zero, so some ranking has no profit. -/
theorem iInf_profit_nonpos {n : ℕ} (M : Market n) (x : Portfolio n) (μ : PMF (Ranking (Fin n)))
    (h : ∀ i j, s(i, j) ∈ M.quoted → (μ.toOuterMeasure {R | R.above i j}).toReal = M.price i j) :
    ⨅ R, x.profit M R ≤ 0 := by
  have hmean : ∑ R, (μ R).toReal * x.profit M R = 0 := by
    simp only [Portfolio.profit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    have h1 := h e.1 e.2 (Finset.mem_filter.1 he).2.2
    rw [prob_above] at h1
    calc ∑ R, (μ R).toReal * (x.position e.1 e.2 * (R.indicator e.1 e.2 - M.price e.1 e.2))
        = x.position e.1 e.2 * (∑ R, (μ R).toReal * R.indicator e.1 e.2)
          - x.position e.1 e.2 * M.price e.1 e.2 * ∑ R, (μ R).toReal := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun R _ => by ring
      _ = 0 := by rw [h1, sum_toReal_law]; ring
  calc ⨅ R, x.profit M R = ∑ R, (μ R).toReal * ⨅ R, x.profit M R := by
        rw [← Finset.sum_mul, sum_toReal_law, one_mul]
    _ ≤ ∑ R, (μ R).toReal * x.profit M R := Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow R) ENNReal.toReal_nonneg
    _ = 0 := hmean

/-! ## Simple bounds for guaranteed profits -/

/-- No bet can win more than its stake. -/
theorem profit_le_size {n : ℕ} (M : Market n) (x : Portfolio n) (R : Ranking (Fin n)) :
    x.profit M R ≤ x.size M := by
  refine Finset.sum_le_sum fun e he => ?_
  have hq := (Finset.mem_filter.1 he).2.2
  have h0 := M.price_pos _ _ hq
  have h1 := M.price_lt_one _ _ hq
  have h2 := R.indicator_nonneg e.1 e.2
  have h3 := R.indicator_le_one e.1 e.2
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem guaranteedProfits_le_one {n k : ℕ} {m : ℝ} (hm : m ∈ guaranteedProfits n k) : m ≤ 1 := by
  obtain ⟨M, -, x, hx, rfl⟩ := hm
  exact (ciInf_le (Set.finite_range _).bddBelow (Ranking.ofPerm (Equiv.refl _))).trans
    ((profit_le_size M x _).trans hx.le)

theorem bddAbove_guaranteedProfits (n k : ℕ) : BddAbove (guaranteedProfits n k) :=
  ⟨1, fun _ => guaranteedProfits_le_one⟩

theorem GStar_le_one (n k : ℕ) : GStar n k ≤ 1 := Real.sSup_le (fun _ => guaranteedProfits_le_one) zero_le_one

/-- The market in which the name with the smaller index finishes above the other with price `p`, for each pair
in `E`. -/
def tiltMarket {n : ℕ} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Market n where
  quoted := E
  price i j := if i < j then p else 1 - p
  distinct := hE
  price_pos i j _ := by split <;> linarith
  price_lt_one i j _ := by split <;> linarith
  price_swap i j h := by
    have hij : i ≠ j := fun h' => hE _ h (by simpa using h')
    rcases lt_or_gt_of_ne hij with h' | h' <;> simp [h', h'.not_gt]

/-- The weight `p` on `true` and `1 - p` on `false`. -/
def coinWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem coinWeight_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 ≤ coinWeight p b := by
  cases b
  · simpa [coinWeight] using h1.le
  · simpa [coinWeight] using h0.le

theorem sum_coinWeight (p : ℝ) : ∑ b, coinWeight p b = 1 := by simp [coinWeight]

/-- The natural order with probability `p` and the reverse order with probability `1 - p`. -/
def tiltLaw (n : ℕ) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : PMF (Ranking (Fin n)) :=
  (lawOfWeights (coinWeight p) (coinWeight_nonneg h0 h1) (sum_coinWeight p)).map fun b =>
    Ranking.ofPerm (if b then Equiv.refl _ else Fin.revPerm)

theorem tiltLaw_above {n : ℕ} (p : ℝ) (h0 : 0 < p) (h1 : p < 1) {i j : Fin n} (hij : i ≠ j) :
    ((tiltLaw n p h0 h1).toOuterMeasure {R | R.above i j}).toReal = if i < j then p else 1 - p := by
  classical
  have h2 : 0 ≤ 1 - p := by linarith
  rw [tiltLaw, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool]
  rcases lt_or_gt_of_ne hij with h | h <;>
    simp [Set.indicator, Ranking.ofPerm, lawOfWeights, coinWeight, PMF.ofFintype_apply, h, h.not_gt, h0.le, h2]

theorem tiltMarket_law {n : ℕ} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (p : ℝ) (h0 : 0 < p)
    (h1 : p < 1) (i j : Fin n) (h : s(i, j) ∈ (tiltMarket E hE p h0 h1).quoted) :
    ((tiltLaw n p h0 h1).toOuterMeasure {R | R.above i j}).toReal = (tiltMarket E hE p h0 h1).price i j :=
  tiltLaw_above p h0 h1 fun h' => hE _ h (by simpa using h')

theorem tiltMarket_consistent {n : ℕ} (k : ℕ) (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (p : ℝ)
    (h0 : 0 < p) (h1 : p < 1) : Nonempty (ConsistentModel k (tiltMarket E hE p h0 h1)) :=
  ⟨.ofLaw k _ _ (tiltMarket_law E hE p h0 h1)⟩

/-- The portfolio that buys one contract on each pair, on the name with the smaller index. -/
def longPortfolio (n : ℕ) : Portfolio n where
  position i j := if i < j then 1 else if j < i then -1 else 0
  antisymm i j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]

/-- One contract bought at the price `p` loses at most `p`. -/
theorem single_contract (n k : ℕ) (hn : 2 ≤ n) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    ∃ m ∈ guaranteedProfits n k, -p ≤ m := by
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
  have hE : ∀ e ∈ ({s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} : Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    rw [Finset.mem_singleton.1 he]
    simp
  have hpairs : (tiltMarket _ hE p h0 h1).pairs = {((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))} := by
    ext ⟨i, j⟩
    simp only [Market.pairs, tiltMarket, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h' | ⟨rfl, rfl⟩⟩
      · exact h'
      · exact absurd h hlt.not_gt
    · rintro ⟨rfl, rfl⟩
      exact ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨_, ⟨_, tiltMarket_consistent k _ hE p h0 h1, longPortfolio n, ?_, rfl⟩, le_ciInf fun R => ?_⟩
  · rw [Portfolio.size, hpairs, Finset.sum_singleton]
    simp [longPortfolio]
  · rw [Portfolio.profit, hpairs, Finset.sum_singleton]
    have := R.indicator_nonneg (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    simp only [longPortfolio, tiltMarket, hlt, ite_true, one_mul]
    linarith

theorem GStar_nonneg (n k : ℕ) : 0 ≤ GStar n k := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine le_of_eq (.symm ?_)
    have : guaranteedProfits n k = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun m hm => ?_
      obtain ⟨M, -, x, hx, -⟩ := hm
      have h : M.pairs = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        have h1 : e.1.val < e.2.val := (Finset.mem_filter.1 he).2.1
        have := e.2.isLt
        omega
      rw [Portfolio.size, h, Finset.sum_empty] at hx
      exact zero_ne_one hx
    rw [GStar, this, Real.sSup_empty]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, h⟩ := single_contract n k hn (min ε (1 / 2)) (by positivity)
      ((min_le_right _ _).trans_lt (by norm_num))
    have h1 : m ≤ GStar n k := le_csSup (bddAbove_guaranteedProfits n k) hm
    have h2 := min_le_left ε (1 / 2)
    linarith

/-- A model at level `n` has a law on the rankings of all `n` names. -/
theorem GStar_self (n : ℕ) : GStar n n = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (GStar_nonneg n n)
  rintro m ⟨M, ⟨N⟩, x, -, rfl⟩
  refine iInf_profit_nonpos M x ((N.law Finset.univ (by simp)).map fun R =>
    { above := fun i j => R.above ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
      isStrictTotalOrder :=
        { irrefl := fun i => R.isStrictTotalOrder.irrefl ⟨i, Finset.mem_univ i⟩
          trans := fun i j k => R.isStrictTotalOrder.trans ⟨i, _⟩ ⟨j, _⟩ ⟨k, _⟩
          trichotomous := fun i j h1 h2 => congrArg (fun a => a.1)
            (R.isStrictTotalOrder.trichotomous ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ h1 h2) } }) ?_
  intro i j hij
  rw [PMF.toOuterMeasure_map_apply]
  exact N.law_above Finset.univ (by simp) ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ hij

/-- For `n ≥ 2` the supremum in the definition of `G*` is a least upper bound. -/
theorem isLUB_GStar (n k : ℕ) (hn : 2 ≤ n) : IsLUB (guaranteedProfits n k) (GStar n k) := by
  obtain ⟨m, hm, -⟩ := single_contract n k hn (1 / 2) (by norm_num) (by norm_num)
  exact isLUB_csSup ⟨m, hm⟩ (bddAbove_guaranteedProfits n k)

end ConsistentRankingLawsEveryFixedFractionBelowOne
