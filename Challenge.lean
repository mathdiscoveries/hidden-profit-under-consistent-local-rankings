/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Consistent local rankings can hide a sure profit at every fixed fraction below one

A market quotes prices for bets of the form "name `i` finishes above name `j`" on `n` names. All `n!` strict rankings
are possible. A *`k`-consistent model* gives a probability law on rankings to every set of at most `k` names. The laws
match the prices of the quoted pairs, and restriction to a subset gives exactly the law of the subset. The number
`G*(n, k)` is the supremum of the minimum profit over all rankings, taken over the markets on `n` names with a
`k`-consistent model and the portfolios of size `1`.

* `hidden_profit_explicit`, `hidden_profit_pos`: for every `0 < d < 1`, `G*(n, ⌊d n⌋)` stays above a positive constant
  for all large `n`. The first theorem has explicit constants.
* `limiting_envelope_pos`, `no_threshold_below_one`: the consequences for `H*(d) = limsup_n G*(n, ⌊d n⌋)`.
* `exact_values_up_to_six`: the exact values of `G*(n, k)` for `2 ≤ k ≤ n ≤ 6`.
* `gluing_upper_bound`: an upper bound for `G*(n, k)` for all `n ≥ 2` and `1 ≤ k ≤ n`.
* `directed_cycle_iff`, `directed_triangle_admissible`: when a directed cycle with equal prices has a consistent model.

The proofs in this file are placeholders.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne

/-! ## Rankings

The `n` names are the elements of `Fin n`. -/

/-- A strict ranking of the elements of `α`: `above i j` says that `i` finishes above `j`, and this relation is a
strict total order. The possible outcomes of a market on `n` names are all rankings of `Fin n`. -/
structure Ranking.{u} (α : Type u) where
  above : α → α → Prop
  isStrictTotalOrder : IsStrictTotalOrder α above

/-- The number `[i ≺ j]`: it is `1` if `i` finishes above `j`, and `0` otherwise. -/
def Ranking.indicator.{u} {α : Type u} (R : Ranking α) (i j : α) : ℝ :=
  open Classical in if R.above i j then 1 else 0

/-- The restriction of a ranking of the names in `A` to a subset `B`: the names of `B` keep their order. -/
def Ranking.restrict {n : ℕ} {A B : Finset (Fin n)} (h : B ⊆ A) (R : Ranking A) : Ranking B where
  above i j := R.above ⟨i.1, h i.2⟩ ⟨j.1, h j.2⟩
  isStrictTotalOrder :=
    @RelEmbedding.isStrictTotalOrder B A _ _
      ⟨⟨fun i => ⟨i.1, h i.2⟩, fun _ _ e => Subtype.ext (congrArg (fun a : A => a.1) e)⟩, Iff.rfl⟩
      R.isStrictTotalOrder

/-! ## Markets and portfolios -/

/-- A market on `n` names. `quoted` is the set `E` of quoted pairs, which are unordered pairs of distinct names. For a
quoted pair, `price i j` is the price of the contract that pays `1` if `i` finishes above `j`. It lies strictly
between `0` and `1`, and the two orientations have prices with sum `1`. The value of `price` at a pair that is not
quoted plays no role. -/
structure Market (n : ℕ) where
  quoted : Finset (Sym2 (Fin n))
  price : Fin n → Fin n → ℝ
  distinct : ∀ e ∈ quoted, ¬ e.IsDiag
  price_pos : ∀ i j, s(i, j) ∈ quoted → 0 < price i j
  price_lt_one : ∀ i j, s(i, j) ∈ quoted → price i j < 1
  price_swap : ∀ i j, s(i, j) ∈ quoted → price j i = 1 - price i j

/-- The quoted pairs of a market, each listed once, with the smaller index first. -/
def Market.pairs {n : ℕ} (M : Market n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ s(e.1, e.2) ∈ M.quoted

/-- A portfolio: real positions `x i j` with `x j i = - x i j`. Only the positions in quoted pairs enter its size and
its profit. -/
structure Portfolio (n : ℕ) where
  position : Fin n → Fin n → ℝ
  antisymm : ∀ i j, position j i = -position i j

/-- The size of a portfolio: the sum of `|x i j|` over the quoted pairs, each counted once. -/
def Portfolio.size {n : ℕ} (x : Portfolio n) (M : Market n) : ℝ :=
  ∑ e ∈ M.pairs, |x.position e.1 e.2|

/-- The profit of a portfolio in the ranking `R`: the sum of `x i j * ([i ≺ j] - p i j)` over the quoted pairs, each
counted once. The summand is the same for both orientations of a pair. -/
def Portfolio.profit {n : ℕ} (x : Portfolio n) (M : Market n) (R : Ranking (Fin n)) : ℝ :=
  ∑ e ∈ M.pairs, x.position e.1 e.2 * (R.indicator e.1 e.2 - M.price e.1 e.2)

/-! ## Consistent models -/

/-- A `k`-consistent model of a market. It has a probability law on the rankings of `A` for every set `A` of at most
`k` names. In each of these laws the probability that `i` finishes above `j` is the price, for all `i, j` in `A` whose
pair is quoted. The law of `A`, restricted to any subset `B`, is exactly the law of `B`. -/
structure ConsistentModel {n : ℕ} (k : ℕ) (M : Market n) where
  law : (A : Finset (Fin n)) → A.card ≤ k → PMF (Ranking A)
  law_above : ∀ (A : Finset (Fin n)) (hA : A.card ≤ k) (i j : A), s(i.1, j.1) ∈ M.quoted →
    ((law A hA).toOuterMeasure {R | R.above i j}).toReal = M.price i.1 j.1
  law_restrict : ∀ (A B : Finset (Fin n)) (hA : A.card ≤ k) (h : B ⊆ A),
    (law A hA).map (Ranking.restrict h) = law B ((Finset.card_le_card h).trans hA)

/-! ## The supremum of the guaranteed profits -/

/-- All guaranteed profits at level `k`: the numbers `min_R profit(R)`, with the minimum over all rankings `R` of the
`n` names, for a market on `n` names that has a `k`-consistent model and a portfolio of size `1` in it. The infimum
is a minimum because there are finitely many rankings. -/
def guaranteedProfits (n k : ℕ) : Set ℝ :=
  {m | ∃ M : Market n, Nonempty (ConsistentModel k M) ∧
    ∃ x : Portfolio n, x.size M = 1 ∧ m = ⨅ R : Ranking (Fin n), x.profit M R}

/-- The number `G*(n, k)`: the supremum of the guaranteed profits. For `n ≥ 2` the set is nonempty and bounded above
by `1`. For `n ≤ 1` there are no pairs, the set is empty and the value is `0`. -/
def GStar (n k : ℕ) : ℝ := sSup (guaranteedProfits n k)

/-- The limiting upper envelope `H*(d) = limsup_n G*(n, ⌊d n⌋)`. -/
def HStar (d : ℝ) : ℝ := Filter.limsup (fun n : ℕ => GStar n ⌊d * n⌋₊) Filter.atTop

/-! ## The directed cycle -/

/-- The market is a directed cycle with common forward price `1 - η`: the quoted pairs are `{i, i + 1}` for all `i`,
with the last name followed by the first, and the contract that pays if `i` finishes above `i + 1` costs `1 - η`. -/
def Market.IsDirectedCycle {n : ℕ} (M : Market n) (η : ℝ) : Prop :=
  M.quoted = Finset.univ.image (fun i => s(i, finRotate n i)) ∧
    ∀ i, M.price i (finRotate n i) = 1 - η

/-! ## The explicit constants -/

/-- A list of the constants of the theorem that depend on `d`. All of them are natural numbers. -/
structure Constants where
  (s K D C B q P L T h b₀ R U V c H Z W N₀ n₀ : ℕ)

/-- The constants of the theorem at the fraction `d`, with `a = 10⁹` and `1/β = 10⁸`. Here `q` is the least prime
greater than `K`, and `T` is the least power of two greater than `P ^ (2a + 2)`. So `2T` is a power of two and `h` is
its exact logarithm to base two. -/
def constants (d : ℝ) : Constants :=
  let a : ℕ := 10 ^ 9
  let invβ : ℕ := 10 ^ 8
  let s : ℕ := ⌈8 / (1 - d)⌉₊
  let K : ℕ := 64 * s
  let D : ℕ := 128 * s * invβ
  let C : ℕ := D * K
  let B : ℕ := K.factorial
  let q : ℕ := sInf {m : ℕ | m.Prime ∧ K < m}
  let P : ℕ := (1000 * a * s * B * C * q) ^ (100 * s)
  let L : ℕ := P ^ (2 * a)
  let T : ℕ := sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ P ^ (2 * a + 2) < m}
  let h : ℕ := Nat.log 2 (2 * T)
  let b₀ : ℕ := 5 * (P * L + h)
  let R : ℕ := (6 + q) * (4 * T + 2 * C * P * L * invβ) + B * q
  let U : ℕ := 7 * (h + 2 * C * P * L * invβ)
  let V : ℕ := 24 * (C + 1)
  let c : ℕ := U * V + 1
  let H : ℕ := V * R ^ 2
  let Z : ℕ := 8 * R ^ 2 + 5 * H * b₀
  let W : ℕ := Z + 2 * c * (Z + 1)
  let N₀ : ℕ := 6 * ⌈((max (max (10 ^ 6) (16 * R ^ 2)) (max ((2 * c + 1) * s) (12 * s)) : ℕ) : ℚ) / 6⌉₊
  let n₀ : ℕ := b₀ * N₀ + 2 * c + 1
  ⟨s, K, D, C, B, q, P, L, T, h, b₀, R, U, V, c, H, Z, W, N₀, n₀⟩

/-! ## The fixed-fraction theorem -/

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
  sorry

/-- **Hidden profit at every fixed fraction below one.** For every real `d` with `0 < d < 1` there are a constant
`c > 0` and a size `n0` with `G*(n, ⌊d n⌋) ≥ c` for every `n ≥ n0`. The constant `c` depends on `d` and not on `n`. -/
theorem hidden_profit_pos (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n ≥ n0, c ≤ GStar n ⌊d * n⌋₊ := by
  sorry

/-- **The limits.** For `0 < d < 1`, `H*(d) ≥ liminf_n G*(n, ⌊d n⌋) ≥ 1 / (2 W) > 0`, with the explicit constant `W`
at `d`. -/
theorem limiting_envelope_pos (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    0 < 1 / (2 * ((constants d).W : ℝ)) ∧
      1 / (2 * ((constants d).W : ℝ)) ≤
        Filter.liminf (fun n : ℕ => GStar n ⌊d * n⌋₊) Filter.atTop ∧
      Filter.liminf (fun n : ℕ => GStar n ⌊d * n⌋₊) Filter.atTop ≤ HStar d := by
  sorry

/-- **No threshold below one.** There is no real `d₀ < 1` such that `H*(d) = 0` for all `d` with `0 < d < 1` and
`d₀ < d`. -/
theorem no_threshold_below_one :
    ¬ ∃ d₀ : ℝ, d₀ < 1 ∧ ∀ d : ℝ, 0 < d → d₀ < d → d < 1 → HStar d = 0 := by
  sorry

/-! ## Exact values and an upper bound -/

/-- **Exact values up to six names.** For `2 ≤ k ≤ n ≤ 6` the number `G*(n, k)` is `1/3` if `k = 2` and `n ≥ 3`, it is
`1/18` if `n = 6` and `k = 3`, and it is `0` otherwise. The first part says that this value is the least upper bound
of the set of guaranteed profits, so the set is nonempty and bounded above. -/
theorem exact_values_up_to_six (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ 6) :
    IsLUB (guaranteedProfits n k)
        (if k = 2 ∧ 3 ≤ n then 1 / 3 else if n = 6 ∧ k = 3 then 1 / 18 else 0) ∧
      GStar n k = if k = 2 ∧ 3 ≤ n then 1 / 3 else if n = 6 ∧ k = 3 then 1 / 18 else 0 := by
  sorry

/-- **An upper bound for every size.** For `n ≥ 2` and `1 ≤ k ≤ n`,
`G*(n, k) ≤ (n - k + 1) (n - k) / (n (n - 1))`. -/
theorem gluing_upper_bound (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    GStar n k ≤ ((n : ℝ) - k + 1) * ((n : ℝ) - k) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  sorry

/-! ## The directed cycle -/

/-- **The directed cycle on at least four names.** Let `n ≥ 4` and `0 < η < 1`. A market that is a directed `n`-cycle
with common forward price `1 - η` has an `(n - 1)`-consistent model if and only if `1/n ≤ η ≤ 1 - 1/n`. -/
theorem directed_cycle_iff (n : ℕ) (hn : 4 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (M : Market n)
    (hM : M.IsDirectedCycle η) :
    Nonempty (ConsistentModel (n - 1) M) ↔ 1 / (n : ℝ) ≤ η ∧ η ≤ 1 - 1 / (n : ℝ) := by
  sorry

/-- **The directed cycle on three names.** For every `η` with `0 < η < 1`, a market that is a directed `3`-cycle with
common forward price `1 - η` has a `2`-consistent model. -/
theorem directed_triangle_admissible (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (M : Market 3)
    (hM : M.IsDirectedCycle η) :
    Nonempty (ConsistentModel 2 M) := by
  sorry

end ConsistentRankingLawsEveryFixedFractionBelowOne
