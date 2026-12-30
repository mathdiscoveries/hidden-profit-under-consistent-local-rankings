/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.FixedSize
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Constants
public import ConsistentRankingLawsEveryFixedFractionBelowOne.SmallSizes
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Gluing
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Cycle
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Guaranteed
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Pairs

/-!
# The fixed-fraction theorem

The construction at one size gives a hidden profit for all large sizes, and the statements on limits follow.
The other compared theorems are in `SmallSizes`, `Gluing` and `Cycle`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Filter

theorem constants_q (d : ℝ) : (constants d).q.Prime ∧ (constants d).K < (constants d).q := by
  have hne : {m : ℕ | m.Prime ∧ (constants d).K < m}.Nonempty := by
    obtain ⟨m, h1, h2⟩ := Nat.exists_infinite_primes ((constants d).K + 1)
    exact ⟨m, h2, h1⟩
  exact ⟨(Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2⟩

theorem constants_s_bounds (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) : 9 ≤ (constants d).s ∧ (8 : ℝ) ≤ (constants d).s * (1 - d) := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 8 / (1 - d) ≤ (constants d).s := Nat.le_ceil _
  refine ⟨?_, (div_le_iff₀ h1).1 h2⟩
  have h3 : (8 : ℝ) < (constants d).s := lt_of_lt_of_le (by rw [lt_div_iff₀ h1]; linarith) h2
  have h4 : 8 < (constants d).s := by exact_mod_cast h3
  exact h4

/-- The constants of the theorem satisfy the numerical relations. -/
theorem constants_numbers (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    Numbers (10 ^ 9) (constants d).s (constants d).K (constants d).D (constants d).C (constants d).B (constants d).q
      (constants d).P ((constants d).P / (constants d).s) (constants d).L ((constants d).L / 2) (constants d).T (constants d).h ∧
      (constants d).s * (constants d).h ≤ (constants d).P :=
  numbers_of_eq (X := 1000 * 10 ^ 9 * (constants d).s * (constants d).B * (constants d).C * (constants d).q) rfl
    (constants_s_bounds d hd0 hd1).1 rfl rfl rfl rfl (constants_q d).1 (constants_q d).2 rfl rfl rfl rfl rfl

/-- The size `N₀` is a multiple of six that is at least the four numbers in its definition. -/
theorem constants_N₀ (d : ℝ) : ∃ G₀ : ℕ, (constants d).N₀ = 6 * G₀ ∧ 10 ^ 6 ≤ 6 * G₀ ∧ 16 * (constants d).R ^ 2 ≤ 6 * G₀ ∧
    (2 * (constants d).c + 1) * (constants d).s ≤ 6 * G₀ ∧ 12 * (constants d).s ≤ 6 * G₀ := by
  have key : ∀ m : ℕ, m ≤ 6 * ⌈(m : ℚ) / 6⌉₊ := fun m => by
    have h1 := Nat.le_ceil ((m : ℚ) / 6)
    have h2 : (m : ℚ) ≤ 6 * (⌈(m : ℚ) / 6⌉₊ : ℚ) := by linarith
    exact_mod_cast h2
  have h1 := key (max (max (10 ^ 6) (16 * (constants d).R ^ 2)) (max ((2 * (constants d).c + 1) * (constants d).s) (12 * (constants d).s)))
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans h1
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans h1
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans h1

/-- **The theorem with explicit constants.** Let `0 < d < 1` and let `W` and `n₀` be the explicit constants at `d`.
Then `W > 0`. For every `n ≥ n₀` there is a market on `n` names that has a `⌊d n⌋`-consistent model, and a portfolio
of size `1` in it whose profit is at least `1 / (2 W)` in every ranking. Hence `G*(n, ⌊d n⌋) ≥ 1 / (2 W)` for every
`n ≥ n₀`. -/
theorem hidden_profit_explicit (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    0 < (constants d).W ∧
      ∀ n : ℕ, (constants d).n₀ ≤ n →
        (∃ M : Market n, Nonempty (ConsistentModel ⌊d * n⌋₊ M) ∧
          ∃ x : Portfolio n, x.size M = 1 ∧
            ∀ R : Ranking (Fin n), 1 / (2 * ((constants d).W : ℝ)) ≤ x.profit M R) ∧
        1 / (2 * ((constants d).W : ℝ)) ≤ GStar n ⌊d * n⌋₊ := by
  obtain ⟨H, hsh⟩ := constants_numbers d hd0 hd1
  obtain ⟨hs, hds⟩ := constants_s_bounds d hd0 hd1
  obtain ⟨G₀, hN₀, h1, h2, h3, h4⟩ := constants_N₀ d
  have hb : 0 < (constants d).b₀ := by
    rw [show (constants d).b₀ = 5 * ((constants d).P * (constants d).L + (constants d).h) from rfl]
    have := Nat.mul_pos H.P_pos H.L_pos
    omega
  have key : ∀ n : ℕ, (constants d).n₀ ≤ n → 0 < (constants d).W ∧ ∃ M : Market n, Nonempty (ConsistentModel ⌊d * n⌋₊ M) ∧
      ∃ x : Portfolio n, x.size M = 1 ∧ ∀ R : Ranking (Fin n), 1 / (2 * ((constants d).W : ℝ)) ≤ x.profit M R := by
    intro n hn
    have hn' : (constants d).b₀ * (6 * G₀) + 2 * (constants d).c + 1 ≤ n := by
      rw [← hN₀]; exact hn
    set b₀ := (constants d).b₀
    set c := (constants d).c
    let G := (n - 2 * c - 1) / (6 * b₀)
    have h6b : 0 < 6 * b₀ := by omega
    have hG0 : G₀ ≤ G := (Nat.le_div_iff_mul_le h6b).2 (by
      rw [show G₀ * (6 * b₀) = b₀ * (6 * G₀) by ring]; omega)
    have hG1 : b₀ * (6 * G) + 2 * c + 1 ≤ n := by
      have h5 : G * (6 * b₀) ≤ n - 2 * c - 1 := Nat.div_mul_le_self _ _
      rw [show G * (6 * b₀) = b₀ * (6 * G) by ring] at h5
      omega
    have hG2 : n < b₀ * (6 * (G + 1)) + 2 * c + 1 := by
      have h5 : n - 2 * c - 1 < (G + 1) * (6 * b₀) := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) h6b
      rw [show (G + 1) * (6 * b₀) = b₀ * (6 * (G + 1)) by ring] at h5
      omega
    have hk : ((max 2 ⌊d * n⌋₊ : ℕ) : ℝ) ≤ max 2 (d * n) := by
      rw [Nat.cast_max]
      exact max_le_max (by norm_num) (Nat.floor_le (by positivity))
    have hlevel := level_bound (G := G) hs hds H.P_pos H.L_pos hsh rfl (h3.trans (by omega)) (h4.trans (by omega)) hG2 hk
    obtain ⟨hW, M, ⟨hM⟩, x, hx, hp⟩ := exists_profit_of_numbers H (b₀ := b₀) (R := (constants d).R) (U := (constants d).U)
      (V := (constants d).V) (c := c) (H₁ := (constants d).H) (Z := (constants d).Z) (W := (constants d).W) (G := G) (n := n)
      (k := max 2 ⌊d * n⌋₊) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (h2.trans (by omega)) (le_max_left _ _) hlevel hG1
    exact ⟨hW, M, ⟨hM.lower (le_max_right _ _)⟩, x, hx, hp⟩
  refine ⟨(key _ le_rfl).1, fun n hn => ⟨(key n hn).2, ?_⟩⟩
  obtain ⟨-, M, hM, x, hx, hp⟩ := key n hn
  exact le_GStar M hM x hx hp

/-- **Hidden profit at every fixed fraction below one.** For every real `d` with `0 < d < 1` there are a constant
`c > 0` and a size `n0` with `G*(n, ⌊d n⌋) ≥ c` for every `n ≥ n0`. The constant `c` depends on `d` and not on `n`. -/
theorem hidden_profit_pos (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n ≥ n0, c ≤ GStar n ⌊d * n⌋₊ := by
  obtain ⟨hW, h⟩ := hidden_profit_explicit d hd0 hd1
  have hW' : (0 : ℝ) < (constants d).W := Nat.cast_pos.2 hW
  exact ⟨1 / (2 * ((constants d).W : ℝ)), by positivity, (constants d).n₀, fun n hn => (h n hn).2⟩

/-- **The limits.** For `0 < d < 1`, `H*(d) ≥ liminf_n G*(n, ⌊d n⌋) ≥ 1 / (2 W) > 0`, with the explicit constant `W`
at `d`. -/
theorem limiting_envelope_pos (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    0 < 1 / (2 * ((constants d).W : ℝ)) ∧
      1 / (2 * ((constants d).W : ℝ)) ≤
        Filter.liminf (fun n : ℕ => GStar n ⌊d * n⌋₊) Filter.atTop ∧
      Filter.liminf (fun n : ℕ => GStar n ⌊d * n⌋₊) Filter.atTop ≤ HStar d := by
  obtain ⟨hW, h⟩ := hidden_profit_explicit d hd0 hd1
  have hW' : (0 : ℝ) < (constants d).W := Nat.cast_pos.2 hW
  have hab : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => GStar n ⌊d * n⌋₊ :=
    isBoundedUnder_of ⟨1, fun n => GStar_le_one n _⟩
  have hbe : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ => GStar n ⌊d * n⌋₊ :=
    isBoundedUnder_of ⟨0, fun n => GStar_nonneg n _⟩
  refine ⟨by positivity, ?_, liminf_le_limsup hab hbe⟩
  exact le_liminf_of_le hab.isCoboundedUnder_ge (eventually_atTop.2 ⟨(constants d).n₀, fun n hn => (h n hn).2⟩)

/-- **No threshold below one.** There is no real `d₀ < 1` such that `H*(d) = 0` for all `d` with `0 < d < 1` and
`d₀ < d`. -/
theorem no_threshold_below_one :
    ¬ ∃ d₀ : ℝ, d₀ < 1 ∧ ∀ d : ℝ, 0 < d → d₀ < d → d < 1 → HStar d = 0 := by
  rintro ⟨d₀, h1, h⟩
  have h2 : max d₀ 0 < 1 := max_lt h1 one_pos
  have h3 : d₀ < (max d₀ 0 + 1) / 2 := by linarith [le_max_left d₀ 0]
  have h4 : 0 < (max d₀ 0 + 1) / 2 := by linarith [le_max_right d₀ 0]
  have h5 : (max d₀ 0 + 1) / 2 < 1 := by linarith
  have h6 := limiting_envelope_pos _ h4 h5
  have h7 := h _ h4 h3 h5
  linarith [h6.1, h6.2.1, h6.2.2]

end ConsistentRankingLawsEveryFixedFractionBelowOne
