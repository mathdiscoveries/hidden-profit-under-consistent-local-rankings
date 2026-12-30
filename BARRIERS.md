# Formalization status (`ConsistentRankingLawsEveryFixedFractionBelowOne`)

**Remaining barriers: 0 of 8 compared theorems. External hypotheses: 0.**

All 8 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Main modules of the proof |
|---|---|---|---|
| 1 | `hidden_profit_explicit` | proved | `Constants`, `FixedSize`, `Realize`, `Main` |
| 2 | `hidden_profit_pos` | proved | `Main` |
| 3 | `limiting_envelope_pos` | proved | `Main` |
| 4 | `no_threshold_below_one` | proved | `Main` |
| 5 | `exact_values_up_to_six` | proved | `SmallUpper`, `SmallLarge`, `SmallLower`, `SmallSizes` |
| 6 | `gluing_upper_bound` | proved | `Gluing` |
| 7 | `directed_cycle_iff` | proved | `Pairs`, `Cycle` |
| 8 | `directed_triangle_admissible` | proved | `Pairs`, `Cycle` |

## Antecedents

The earlier unpublished study of the (1−d)² bound supplies the common-set argument for k ≥ 2, the cycle cases, the table through five names and the six-name fence lower bound. Charikar, Makarychev and Makarychev and Kenkre et al. give prior sublinear ordering gaps. SignedLaw adapts ideas of Grigoriev and Schoenebeck. DoubleDescription and ConeRun use the method described by Fukuda and Prodon. For G*(6, 3) ≥ 1/18 we independently prove the six-name case of the fence inequality in Doignon, Fiorini and Joret, equation (2), with three matched pairs. The written proof counts forced comparisons. In Lean, `fence_score_check` checks that the score is at least −1 on all 720 rankings. Regenwetter, Dana and Davis-Stober review the small triangle cases, and Atserias and Kolaitis discuss acyclic extension. See the README and formalization.yaml for the full references, betting literature and companion comparisons. All proofs here are internal.

## Outside the compared statements

- It is not claimed that the profit bound `1 / (2 W)` is optimal. The exact value of `H*(d)` is not determined for any `d` with `0 < d < 1`.
- The positive lower bound is for a fixed fraction. The upper bound also applies to `1 ≤ k ≤ n` with `k/n` tending to one.
- The complete table for `2 ≤ k ≤ n` stops at six names. The library also proves `G*(n, n) = 0` for every `n` (`GStar_self`).
- Transaction costs and limits on positions are not treated.
