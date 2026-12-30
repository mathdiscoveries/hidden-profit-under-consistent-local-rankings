/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.SmallLower
public import ConsistentRankingLawsEveryFixedFractionBelowOne.SmallLarge

/-!
# The exact values up to six names

The four upper bounds and the two lower bounds, moved to all sizes up to six by the two monotonicity rules.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


/-- The value of `G*(n, k)` for `2 ≤ k ≤ n ≤ 6`. -/
theorem GStar_up_to_six (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ 6) :
    GStar n k = if k = 2 ∧ 3 ≤ n then 1 / 3 else if n = 6 ∧ k = 3 then 1 / 18 else 0 := by
  by_cases h2 : k = 2
  · subst h2
    by_cases h3 : 3 ≤ n
    · rw [ite_eq_left ⟨rfl, h3⟩]
      exact le_antisymm ((GStar_mono hn).trans GStar_six_two_le) (one_third_le.trans (GStar_mono h3))
    · obtain rfl : n = 2 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact GStar_self 2
  rw [ite_eq_right fun h => h2 h.1]
  have hk3 : 3 ≤ k := by omega
  by_cases h6 : n = 6
  · subst h6
    by_cases h3 : k = 3
    · subst h3
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact le_antisymm GStar_six_three_le one_eighteenth_le
    · rw [ite_eq_right fun h => h3 h.2]
      exact le_antisymm ((GStar_anti (by omega : 4 ≤ k)).trans GStar_six_four) (GStar_nonneg 6 k)
  · rw [ite_eq_right fun h => h6 h.1]
    exact le_antisymm ((GStar_anti hk3).trans ((GStar_mono (by omega : n ≤ 5)).trans GStar_five_three))
      (GStar_nonneg n k)

/-- **Exact values up to six names.** For `2 ≤ k ≤ n ≤ 6` the number `G*(n, k)` is `1/3` if `k = 2` and `n ≥ 3`, it is
`1/18` if `n = 6` and `k = 3`, and it is `0` otherwise. The first part says that this value is the least upper bound
of the set of guaranteed profits, so the set is nonempty and bounded above. -/
theorem exact_values_up_to_six (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ 6) :
    IsLUB (guaranteedProfits n k)
        (if k = 2 ∧ 3 ≤ n then 1 / 3 else if n = 6 ∧ k = 3 then 1 / 18 else 0) ∧
      GStar n k = if k = 2 ∧ 3 ≤ n then 1 / 3 else if n = 6 ∧ k = 3 then 1 / 18 else 0 :=
  ⟨GStar_up_to_six n k hk hkn hn ▸ isLUB_GStar n k (hk.trans hkn), GStar_up_to_six n k hk hkn hn⟩

end ConsistentRankingLawsEveryFixedFractionBelowOne
