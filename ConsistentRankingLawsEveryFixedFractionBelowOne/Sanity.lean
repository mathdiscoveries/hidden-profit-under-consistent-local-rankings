/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Main

/-!
# Witnesses and tests

For each compared theorem that has hypotheses, a choice of data that meets them. For each definition of
`Challenge.lean`, a statement that holds and one that fails.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne.Sanity

open ConsistentRankingLawsEveryFixedFractionBelowOne

/-! ## Two markets for the tests -/

/-- The directed cycle on four names with all prices equal to `1/2`. -/
def squareMarket : Market 4 :=
  tiltMarket (Finset.univ.image fun i => s(i, finRotate 4 i)) (by decide) (1 / 2) (by norm_num) (by norm_num)

/-- The market on two names in which name `0` finishes above name `1` at the price `1/3`. -/
def pairMarket : Market 2 := tiltMarket {s(0, 1)} (by decide) (1 / 3) (by norm_num) (by norm_num)

theorem squareMarket_isDirectedCycle : Market.IsDirectedCycle squareMarket (1 / 2) := by
  refine ⟨rfl, fun i => ?_⟩
  change (if i < finRotate 4 i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 - 1 / 2
  split <;> norm_num

theorem triangleMarket_isDirectedCycle (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Market.IsDirectedCycle (triangleMarket η h0 h1) η :=
  ⟨rfl, fun _ => ite_eq_left rfl⟩

/-! ## A witness for the hypotheses of each compared theorem -/

theorem hidden_profit_explicit_nonvacuous : ∃ (d : ℝ) (_ : 0 < d) (_ : d < 1), True :=
  ⟨99 / 100, by norm_num, by norm_num, trivial⟩

theorem hidden_profit_pos_nonvacuous : ∃ (d : ℝ) (_ : 0 < d) (_ : d < 1), True :=
  ⟨99 / 100, by norm_num, by norm_num, trivial⟩

theorem limiting_envelope_pos_nonvacuous : ∃ (d : ℝ) (_ : 0 < d) (_ : d < 1), True :=
  ⟨99 / 100, by norm_num, by norm_num, trivial⟩

theorem exact_values_up_to_six_nonvacuous : ∃ (n k : ℕ) (_ : 2 ≤ k) (_ : k ≤ n) (_ : n ≤ 6), True :=
  ⟨6, 3, by norm_num, by norm_num, le_rfl, trivial⟩

theorem gluing_upper_bound_nonvacuous : ∃ (n k : ℕ) (_ : 2 ≤ n) (_ : 1 ≤ k) (_ : k ≤ n), True :=
  ⟨6, 3, by norm_num, by norm_num, by norm_num, trivial⟩

theorem directed_cycle_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n) (η : ℝ) (_ : 0 < η) (_ : η < 1) (M : Market n) (_ : M.IsDirectedCycle η), True :=
  ⟨4, le_rfl, 1 / 2, by norm_num, by norm_num, squareMarket, squareMarket_isDirectedCycle, trivial⟩

theorem directed_triangle_admissible_nonvacuous :
    ∃ (η : ℝ) (_ : 0 < η) (_ : η < 1) (M : Market 3) (_ : M.IsDirectedCycle η), True :=
  ⟨1 / 10, by norm_num, by norm_num, triangleMarket (1 / 10) (by norm_num) (by norm_num),
    triangleMarket_isDirectedCycle _ _ _, trivial⟩

/-! ## Rankings -/

/-- Three names have `3!` rankings. -/
theorem ranking_card_three : Nat.card (Ranking (Fin 3)) = 6 := Ranking.card 3

/-- No ranking goes around in a circle. -/
theorem not_ranking_circular : ¬ ∃ R : Ranking (Fin 3), R.above 0 1 ∧ R.above 1 2 ∧ R.above 2 0 :=
  fun ⟨R, h1, h2, h3⟩ => R.irrefl 0 (R.trans (R.trans h1 h2) h3)

/-- No ranking has a tie between two names. -/
theorem not_ranking_tie : ¬ ∃ R : Ranking (Fin 2), ¬ R.above 0 1 ∧ ¬ R.above 1 0 :=
  fun ⟨R, h1, h2⟩ => h2 ((R.above_swap (by decide)).2 h1)

theorem indicator_natural : (Ranking.ofPerm (Equiv.refl (Fin 2))).indicator 0 1 = 1 :=
  Ranking.indicator_of_above (show (0 : Fin 2) < 1 by decide)

theorem indicator_natural_ne : (Ranking.ofPerm (Equiv.refl (Fin 2))).indicator 1 0 ≠ 1 := by
  rw [Ranking.indicator_of_not_above (show ¬ (1 : Fin 2) < 0 by decide)]
  exact zero_ne_one

theorem restrict_natural :
    ((Ranking.toSubset Finset.univ (Ranking.ofPerm (Equiv.refl (Fin 3)))).restrict
      (Finset.subset_univ {0, 2})).above ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  show (0 : Fin 3) < 2 by decide

theorem not_restrict_natural :
    ¬ ((Ranking.toSubset Finset.univ (Ranking.ofPerm (Equiv.refl (Fin 3)))).restrict
      (Finset.subset_univ {0, 2})).above ⟨2, by decide⟩ ⟨0, by decide⟩ :=
  show ¬ (2 : Fin 3) < 0 by decide

/-! ## Markets and portfolios -/

theorem market_prices : Market.price pairMarket 0 1 = 1 / 3 ∧ Market.price pairMarket 1 0 = 2 / 3 := by
  constructor <;> norm_num [pairMarket, tiltMarket]

theorem not_market_quotes_name_with_itself : ¬ ∃ M : Market 3, s(1, 1) ∈ M.quoted :=
  fun ⟨M, h⟩ => M.distinct _ h (by simp)

theorem not_market_free_contract : ¬ ∃ M : Market 2, s(0, 1) ∈ M.quoted ∧ M.price 0 1 = 0 :=
  fun ⟨M, h, h0⟩ => (M.price_pos 0 1 h).ne' h0

theorem pairs_pairMarket : Market.pairs pairMarket = {(0, 1)} := by
  change (Finset.univ.filter fun e : Fin 2 × Fin 2 => e.1 < e.2 ∧ s(e.1, e.2) ∈ {s(0, 1)}) = _
  decide

/-- Each pair is listed in one orientation only. -/
theorem not_pairs_reversed : ¬ (1, 0) ∈ Market.pairs pairMarket := by
  rw [pairs_pairMarket]; decide

theorem portfolio_position : Portfolio.position (longPortfolio 2) 1 0 = -1 := by norm_num [longPortfolio]

theorem not_portfolio_symmetric : ¬ ∃ x : Portfolio 2, x.position 0 1 = 1 ∧ x.position 1 0 = 1 := by
  rintro ⟨x, h1, h2⟩
  have := x.antisymm 0 1
  rw [h1, h2] at this
  norm_num at this

theorem size_triangle (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Portfolio.size (longPortfolio 3) (triangleMarket η h0 h1) = 3 := by
  rw [Portfolio.size, pairs_triangle]
  norm_num [longPortfolio]

/-- A pair counts once, not once for each orientation. -/
theorem size_pair_ne : Portfolio.size (longPortfolio 2) pairMarket ≠ 2 := by
  rw [Portfolio.size, pairs_pairMarket]
  norm_num [longPortfolio]

theorem profit_natural :
    (longPortfolio 2).profit pairMarket (Ranking.ofPerm (Equiv.refl _)) = 2 / 3 := by
  rw [Portfolio.profit, pairs_pairMarket, Finset.sum_singleton, indicator_natural, market_prices.1]
  norm_num [longPortfolio]

/-- The price is paid also when the contract pays nothing. -/
theorem profit_reversed_ne :
    (longPortfolio 2).profit pairMarket (Ranking.ofPerm Fin.revPerm) ≠ 0 := by
  rw [Portfolio.profit, pairs_pairMarket, Finset.sum_singleton,
    Ranking.indicator_of_not_above (show ¬ Fin.revPerm (0 : Fin 2) < Fin.revPerm 1 by decide), market_prices.1]
  norm_num [longPortfolio]

/-! ## Consistent models -/

theorem consistentModel_square : Nonempty (ConsistentModel 3 squareMarket) := tiltMarket_consistent 3 _ _ _ _ _

/-- With forward price `9/10` on a directed triangle no law on all three names matches the prices. -/
theorem not_consistentModel_triangle :
    ¬ Nonempty (ConsistentModel 3 (triangleMarket (1 / 10) (by norm_num) (by norm_num))) := by
  rintro ⟨N⟩
  have hc : (Finset.univ : Finset (Fin 3)).card ≤ 3 := by decide
  let a : (i : Fin 3) → (Finset.univ : Finset (Fin 3)) := fun i => ⟨i, Finset.mem_univ i⟩
  have h : ∀ i : Fin 3, ∑ R, (N.law Finset.univ hc R).toReal * R.indicator (a i) (a (finRotate 3 i)) = 9 / 10 := by
    intro i
    rw [← prob_above, N.law_above Finset.univ hc (a i) (a (finRotate 3 i))
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), (triangleMarket_isDirectedCycle _ _ _).2 i]
    norm_num
  have hle : ∀ R : Ranking (Finset.univ : Finset (Fin 3)),
      R.indicator (a 0) (a 1) + R.indicator (a 1) (a 2) + R.indicator (a 2) (a 0) ≤ 2 := by
    intro R
    by_cases h1 : R.above (a 0) (a 1)
    · by_cases h2 : R.above (a 1) (a 2)
      · rw [Ranking.indicator_of_not_above fun h3 => R.irrefl _ (R.trans (R.trans h1 h2) h3)]
        linarith [R.indicator_le_one (a 0) (a 1), R.indicator_le_one (a 1) (a 2)]
      · rw [Ranking.indicator_of_not_above h2]
        linarith [R.indicator_le_one (a 0) (a 1), R.indicator_le_one (a 2) (a 0)]
    · rw [Ranking.indicator_of_not_above h1]
      linarith [R.indicator_le_one (a 1) (a 2), R.indicator_le_one (a 2) (a 0)]
  have hsum : ∑ R, (N.law Finset.univ hc R).toReal *
      (R.indicator (a 0) (a 1) + R.indicator (a 1) (a 2) + R.indicator (a 2) (a 0)) ≤ 2 := by
    calc _ ≤ ∑ R, (N.law Finset.univ hc R).toReal * 2 :=
          Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hle R) ENNReal.toReal_nonneg
      _ = 2 := by rw [← Finset.sum_mul, sum_toReal_law, one_mul]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [show finRotate 3 0 = 1 by decide] at h0
  rw [show finRotate 3 1 = 2 by decide] at h1
  rw [show finRotate 3 2 = 0 by decide] at h2
  linarith

/-! ## Guaranteed profits -/

/-- One contract bought at a price of `1/10` loses at most `1/10`. -/
theorem guaranteedProfits_contains : ∃ m ∈ guaranteedProfits 3 2, -(1 / 10) ≤ m :=
  single_contract 3 2 (by norm_num) (1 / 10) (by norm_num) (by norm_num)

theorem not_guaranteedProfits_two (n k : ℕ) : ¬ (2 : ℝ) ∈ guaranteedProfits n k :=
  fun h => absurd (guaranteedProfits_le_one h) (by norm_num)

theorem GStar_five_five : GStar 5 5 = 0 := GStar_self 5

theorem GStar_five_five_ne : GStar 5 5 ≠ 1 := by rw [GStar_five_five]; exact zero_ne_one

theorem HStar_one : HStar 1 = 0 := by
  have : (fun n : ℕ => GStar n ⌊(1 : ℝ) * n⌋₊) = fun _ => 0 := funext fun n => by
    rw [one_mul, Nat.floor_natCast, GStar_self]
  rw [HStar, this, Filter.limsup_const]

theorem HStar_one_ne : HStar 1 ≠ 1 := by rw [HStar_one]; exact zero_ne_one

/-! ## Directed cycles -/

theorem isDirectedCycle_triangle :
    Market.IsDirectedCycle (triangleMarket (1 / 10) (by norm_num) (by norm_num)) (1 / 10) :=
  triangleMarket_isDirectedCycle _ _ _

/-- The forward price of `squareMarket` is `1/2`, not `9/10`. -/
theorem not_isDirectedCycle_square : ¬ Market.IsDirectedCycle squareMarket (1 / 10) := by
  intro h
  have h1 := h.2 0
  rw [squareMarket_isDirectedCycle.2 0] at h1
  norm_num at h1

/-! ## Constants -/

theorem constants_s_half : (constants (1 / 2)).s = 16 := by
  change ⌈(8 : ℝ) / (1 - 1 / 2)⌉₊ = 16
  rw [show (8 : ℝ) / (1 - 1 / 2) = (16 : ℕ) by norm_num, Nat.ceil_natCast]

theorem constants_s_three_quarters : (constants (3 / 4)).s = 32 := by
  change ⌈(8 : ℝ) / (1 - 3 / 4)⌉₊ = 32
  rw [show (8 : ℝ) / (1 - 3 / 4) = (32 : ℕ) by norm_num, Nat.ceil_natCast]

/-- The constants depend on `d`. -/
theorem constants_ne : constants (1 / 2) ≠ constants (3 / 4) := fun h => by
  have := congrArg Constants.s h
  rw [constants_s_half, constants_s_three_quarters] at this
  exact absurd this (by decide)

theorem constants_K_half : (constants (1 / 2)).K = 1024 := by
  change 64 * (constants (1 / 2)).s = 1024
  rw [constants_s_half]

/-- The constant `W` is positive for every real `d`. -/
theorem constants_W_ne_zero (d : ℝ) : (constants d).W ≠ 0 := by
  have h : (constants d).W = (constants d).Z + 2 * ((constants d).U * (constants d).V + 1) * ((constants d).Z + 1) :=
    rfl
  rw [h]
  positivity

/-- The number `q` is a prime greater than `K`, and no smaller prime is greater than `K`. -/
theorem constants_q (d : ℝ) : (constants d).q.Prime ∧ (constants d).K < (constants d).q ∧
    ∀ m : ℕ, m.Prime → (constants d).K < m → (constants d).q ≤ m := by
  have hne : {m : ℕ | m.Prime ∧ (constants d).K < m}.Nonempty := by
    obtain ⟨m, h1, h2⟩ := Nat.exists_infinite_primes ((constants d).K + 1)
    exact ⟨m, h2, h1⟩
  exact ⟨(Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2, fun m h1 h2 => Nat.sInf_le ⟨h1, h2⟩⟩

/-- The number `h` is exactly the logarithm of `2T` to base two. -/
theorem constants_h (d : ℝ) : 2 ^ (constants d).h = 2 * (constants d).T := by
  have key : ∀ N : ℕ, 2 ^ Nat.log 2 (2 * sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m}) =
      2 * sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m} := fun N => by
    obtain ⟨⟨e, he⟩, -⟩ := least_power_of_two N
    rw [he, ← pow_succ', Nat.log_pow (by norm_num)]
  exact key _

end ConsistentRankingLawsEveryFixedFractionBelowOne.Sanity
