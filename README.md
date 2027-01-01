# Hidden profit under consistent local ranking laws (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Take a market for bets on who finishes ahead of whom among `n` names. Suppose that every group of up to 99% of the names has a
probability model that matches the prices, and that the models of overlapping groups agree. Can a trader still have a
portfolio that makes money in every possible ranking? This package proves that the answer is yes for some markets of every
large size. The guaranteed profit per unit of portfolio size stays above a positive constant that does not depend on `n`. The
same holds for every fixed fraction `d` with `0 < d < 1`, with a constant that depends on `d`.

## Setting

There are `n` names, and all `n!` strict rankings of them are possible.

- A *market* quotes some pairs of distinct names. For a quoted pair, the contract that pays 1 if `i` finishes above `j` costs
  `p_ij`, with `0 < p_ij < 1` and `p_ji = 1 - p_ij`.
- A *portfolio* has real positions `x_ij = -x_ji`. Its *size* is the sum of `|x_ij|` over the quoted pairs, each counted once.
  Its *profit* in a ranking is the sum of `x_ij ([i above j] - p_ij)` over the quoted pairs, each counted once. There are no
  transaction costs and no limits on positions.
- A *`k`-consistent model* gives every set of at most `k` names a probability law on the rankings of the set. In the law of a
  set, every quoted pair inside the set has its price as probability. The law of a set, restricted to any subset, is exactly
  the law of the subset.
- `G*(n, k)` is the supremum of the profit that is guaranteed in every ranking, over all markets on `n` names with a
  `k`-consistent model and all portfolios of size 1.
- `H*(d)` is the `limsup` of `G*(n, ⌊d n⌋)` as `n` grows.

## What is proved

All 8 theorems of `Challenge.lean`, which are the ones that `comparator.json` lists, are proved without an
external hypothesis. The library has no `sorry` and no `native_decide`, and its theorems use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

**The fixed-fraction theorem.** Let `0 < d < 1`.

1. **`hidden_profit_explicit`.** For the constants `W > 0` and `n₀` that `constants d` in `Challenge.lean` defines, and for every
   `n ≥ n₀`, some market on `n` names has a `⌊d n⌋`-consistent model and a portfolio of size 1 with profit at least `1 / (2 W)` in every ranking. Hence
   `G*(n, ⌊d n⌋) ≥ 1 / (2 W)`.
2. **`hidden_profit_pos`.** There are `c > 0` and `n0` with `G*(n, ⌊d n⌋) ≥ c` for every `n ≥ n0`.
3. **`limiting_envelope_pos`.** `H*(d) ≥ liminf_n G*(n, ⌊d n⌋) ≥ 1 / (2 W) > 0`.
4. **`no_threshold_below_one`.** There is no real `d₀ < 1` such that `H*` is zero at every `d` with `0 < d < 1` and `d₀ < d`.

**Exact values and an upper bound.**

5. **`exact_values_up_to_six`.** For `2 ≤ k ≤ n ≤ 6`, `G*(n, k)` is `1/3` if `k = 2` and `n ≥ 3`, it is `1/18` if `n = 6` and `k = 3`,
   and it is `0` otherwise.
6. **`gluing_upper_bound`.** For `n ≥ 2` and `1 ≤ k ≤ n`, `G*(n, k) ≤ (n - k + 1) (n - k) / (n (n - 1))`.

**Directed cycles.** The quoted pairs form a cycle through all `n` names, and each contract that pays if a name finishes above the
next one costs `1 - η`, with `0 < η < 1`.

7. **`directed_cycle_iff`.** For `n ≥ 4` the market has an `(n - 1)`-consistent model if and only if `1/n ≤ η ≤ 1 - 1/n`.
8. **`directed_triangle_admissible`.** For `n = 3` it has a `2`-consistent model for every such `η`.

The profit bound `1 / (2 W)` is extremely small and `n₀` is extremely large. The lower bound is for a
fixed `d`. If `1 ≤ k ≤ n` and `k / n` tends to one, the upper bound of theorem 6 tends to zero. The theorems do not give the
exact value of `H*(d)` for any `d` with `0 < d < 1`.

## How the proof works

- **A signed law.** A sparse system of linear equations modulo a prime has no approximate solution: every vector violates at least a
  quarter of the equations. Still, under a signed law of total mass one each equation holds in the mean, and the squared
  moduli of functions of few variables have a nonnegative mean (`Expander.lean`, `SignedLaw.lean`).
- **Bits.** The encoding uses independent fair bits and further binary digits, which those bits and the variables of the
  system determine. After one small nonnegative correction, the signed law of the
  bits has nonnegative marginals on every set that leaves out a suitable fraction of the bits (`SpreadMatrix.lean`, `ExposureBound.lean`,
  `Correction.lean`).
- **Rankings.** Each bit becomes a name, placed in one of two gaps between a bounded number of anchor names. The violated equations become a linear
  score of comparisons that is large in every ranking and small on average under the signed law (`Gadget.lean`, `Realize.lean`).
  This gives prices, a consistent model and the portfolio (`SignedModel.lean`).
- **Small cases.** The kernel checks lists of rays of cones for five and six names (`DoubleDescription.lean`, `ConeRun.lean`,
  `Templates.lean`).
- **The upper bound.** The local laws are glued along a set of `k - 1` names, and the errors are averaged over all such
  sets (`Gluing.lean`).

`sources/lean-proof.md` goes through the written proof and names the Lean theorem for each step.

## Files

- `Challenge.lean`: the definitions and the 8 statements, with placeholders for the proofs.
- `Solution.lean`: the same statements with their proofs, from the library `ConsistentRankingLawsEveryFixedFractionBelowOne`.
- `ConsistentRankingLawsEveryFixedFractionBelowOne/Main.lean`: the compared theorems 1 to 4. Theorem 5 is in
  `SmallSizes.lean`, theorem 6 in `Gluing.lean`, and theorems 7 and 8 are in `Cycle.lean`, in the same folder.
- `ConsistentRankingLawsEveryFixedFractionBelowOne/Sanity.lean`: a holding and a failing test for each definition of
  `Challenge.lean`, and examples that meet the hypotheses of the theorems.
- `ConsistentRankingLawsEveryFixedFractionBelowOne/Verify.lean`: the axioms of the theorems of the library.
- `BARRIERS.md`: the status of each theorem.

## Building

```sh
lake build
lake build ConsistentRankingLawsEveryFixedFractionBelowOne.Verify
```

## Conditions in the supporting notes

In the spread estimate in §2 of `sources/proof.md`, take J independent indicators with success probabilities at most p and t ≥ 0. The probability that their sum reaches or exceeds (p + t)J is at most exp(−2t²J). The application has one indicator per column, p = ε/8 and t = 3ε/8.

The bound in `card_mul_eq_le` assumes a positive natural multiplier c. The bound in `least_power_of_two_le` assumes a positive natural input N.

## Prior Work and Antecedents

`sources/litsearch.md` records the search for earlier work. It found no earlier result with a guaranteed profit at a fixed fraction of
the names.

Three works of ours treat the same kind of market.

- *Hidden sure profit under consistent local ranking models is asymptotically at most (1-d)^2* (not public yet) contains the
  inequality of theorem 6 for `k ≥ 2`, theorems 7 and 8, the exact values of theorem 5 for `n ≤ 5`, and the lower bound `G*(6, 3) ≥ 1/18`. It did not settle the fixed fraction question.
- *Consistent local ranking models cap hidden sure profit at (1−d)²/2 by coupling through a frozen core* (not public yet)
  proposes the upper bound `(n - k + 2) (n - k + 1) / (2 n (n - 1))` for `2 ≤ k ≤ n`. It is smaller than the bound of theorem 6 if
  `n - k ≥ 3`, and it is not formalized here.
- *A square-root threshold for hidden profit in ranking markets with few quoted pairs* (not public yet) asks only that no portfolio inside a set of at most `k` names has a sure profit. The laws of overlapping sets need not agree there, so its
  lower bounds do not give those of this package.

Works by others:

- <a name="comparison-c1"></a>Moses Charikar, Konstantin Makarychev and Yury Makarychev, *Integrality gaps for Sherali-Adams relaxations*, STOC 2009, 283–292. [doi:10.1145/1536414.1536455](https://doi.org/10.1145/1536414.1536455). This corrects the C1 comparison in the search log (sources/litsearch.md). For each 0 < ε < 1/4, Theorem 7.1 gives Maximum Acyclic Subgraph examples of infinitely many sizes n. The arc weights sum to one. For some fixed 0 < γ < 1, consistent local orders through size n^γ have expected forward weight at least 1 − ε. Every global order has forward weight at most 1/2 + ε. Short the forward bets in proportion to their weights and cancel opposite positions. The stake is at most one. Mixing in arbitrarily little uniform noise makes prices strictly interior, so the supremal additive margin per unit of absolute stake is at least 1/2 − 2ε. This sublinear level leaves the fixed-fraction question open. The work is cited for comparison only: no theorem of this package states Theorem 7.1 or this margin, and no proof here uses them. We checked the statement and construction in the full text.
- Sreyash Kenkre, Vinayaka Pandit, Manish Purohit and Rishi Saket, *On the Approximability of Digraph Ordering*, [arXiv:1507.00662](https://arxiv.org/abs/1507.00662) (2015). An integrality gap for sublinearly many rounds of the Sherali-Adams hierarchy, for ordering the vertices of a directed graph. The ordering result was read in the full text.
- <a name="comparison-c3"></a>Noah Fleming, Anna Gal, Deniz Imrek and Christophe Marciot, *Separations above TFNP from Sherali-Adams Lower Bounds*, [arXiv:2602.16810](https://arxiv.org/abs/2602.16810) (2026). This corrects the C3 entry and the C3 comparison in the search log (sources/litsearch.md). The O(n) in the entry expresses an upper bound. For the Linear Ordering Principle, Fleming and coauthors credit Dantchev and coauthors with the ordinary high-degree pseudo-expectation. Fleming and coauthors construct a Σ₂-pseudo-expectation of degree n/400 − 1 in Theorem 4.1. This yields a linear degree lower bound for Σ₂-uSA refutations. We checked the attribution and theorem in the full text.
- Yiling Chen, Lance Fortnow, Evdokia Nikolova and David M. Pennock, *Betting on permutations*, EC 2007, 326–335. [doi:10.1145/1250910.1250957](https://doi.org/10.1145/1250910.1250957). Bets that one candidate finishes above another. Computing the optimum worst-case profit for indivisible pair bets is NP-hard. The auctioneer problem does not impose agreement of ranking laws on overlapping groups.
- Shipra Agrawal, Zizhuo Wang and Yinyu Ye, *Parimutuel Betting on Permutations*, [arXiv:0804.2288](https://arxiv.org/abs/0804.2288) (2008). A market mechanism for bets on the positions of the candidates, with marginal prices that can be computed in polynomial time. The full text was not read.
- Jean-Paul Doignon, Samuel Fiorini and Gwenaël Joret, *Facets of the linear ordering polytope: A unification for the fence family through weighted graphs*, Journal of Mathematical Psychology 50 (2006), 251–262. [doi:10.1016/j.jmp.2006.01.001](https://doi.org/10.1016/j.jmp.2006.01.001). We independently prove the three-fence inequality on six names, the case of three matched pairs in Section 2, equation (2) of Doignon, Fiorini and Joret. Our score is the negative of its left side. The written proof counts the off-diagonal comparisons forced by pairs of diagonal wins. In Lean, fence_score_check checks that the score is at least −1 on all 720 rankings. The proof of fence_profit uses that bound, and one_eighteenth_le gives G*(6, 3) ≥ 1/18 in exact_values_up_to_six. We make no claim about facets. The original comparison used only the abstract. We later checked the statement on page 4 of the authors’ manuscript (https://gjoret.be/papers/facets-JMP.pdf#page=4).
- Dima Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity*, Theoretical Computer Science 259 (2001), 613–622. [doi:10.1016/S0304-3975(00)00157-2](https://doi.org/10.1016/S0304-3975%2800%2900157-2). Lower bounds for refutations of parity equations. The signed law of sum_sigma_mul_normSq_nonneg, which gives the squared moduli of functions of low degree a nonnegative mean although the equations have no solution, uses this method for equations over a prime field. The proof was consulted in the full text.
- Grant Schoenebeck, *Linear Level Lasserre Lower Bounds for Certain k-CSPs*, FOCS 2008, 593–602. [doi:10.1109/FOCS.2008.74](https://doi.org/10.1109/FOCS.2008.74). Lower bounds at a linear level for random constraint satisfaction problems. The signed law of sum_sigma_mul_normSq_nonneg, built from equations in which every small combination has many variables, uses this method. The proof was consulted in the full text.
- Komei Fukuda and Alain Prodon, *Double description method revisited*, Combinatorics and Computer Science, LNCS 1120 (1996), 91–111. [doi:10.1007/3-540-61576-8_77](https://doi.org/10.1007/3-540-61576-8_77). The double description method for the rays of a cone. IsRayList.step proves one step of the method, and inCone_run proves that the program used for the small cases is correct. Only the bibliographic record was read for this package.

- Michel Regenwetter, Jason Dana and Clintin P. Davis-Stober, *Testing Transitivity of Preferences on Two-Alternative Forced Choice Data* (2010). [doi:10.3389/fpsyg.2010.00148](https://doi.org/10.3389/fpsyg.2010.00148). The full text reviews sufficiency of the triangle constraints through five alternatives. Our finite certificates independently imply the corresponding zero profits.
- Albert Atserias and Phokion G. Kolaitis, *Consistency, Acyclicity, and Positive Semirings*, [arXiv:2009.09488](https://arxiv.org/abs/2009.09488). The abstract gives context for combining probability laws on acyclic families.

Remarks on the search log (sources/litsearch.md), which stays as it was written:

- The C1 comparison, in the section "Comparisons". The log says of Charikar, Makarychev and Makarychev: "Their gap is a multiplicative approximation ratio, whereas the claim needs an additive profit bound per unit l1 size." Their examples also give an additive margin. For each 0 < ε < 1/4 and infinitely many sizes n, the supremal margin per unit of absolute stake is at least 1/2 − 2ε at level n^γ, for some fixed 0 < γ < 1. The [entry for their work](#comparison-c1) gives the derivation. The log is right that this does not imply the fixed-fraction theorem, because the level is sublinear.
- C3, in the table "Candidates" and in the section "Comparisons". The table says that the unary encoding of the Linear Ordering Principle "requires O(n) rank in the SA system". The O(n) expresses an upper bound, so it does not state a requirement. The comparison credits Fleming et al. with "linear SA rank for refuting the unsatisfiable Linear Ordering Principle". Fleming and coauthors credit Dantchev and coauthors with the ordinary high-degree pseudo-expectation. Their own Theorem 4.1 constructs a Σ₂-pseudo-expectation of degree n/400 − 1, which yields a linear degree lower bound for Σ₂-uSA refutations. See the [entry for their work](#comparison-c3).
- <a name="restatement-a"></a>Restatement A, in the section "Restatements". The log says that the objective value of the local family is "at least g(d) away, additively and after normalising total weight to one, from the value of every linear order". The right statement is one-sided. For every fixed 0 < d < 1 there is a g(d) > 0 such that, for every large n, some market on n names has a ⌊d n⌋-consistent model and a portfolio of size 1 for which the local value exceeds the largest value of a linear order by at least g(d). The arc weights come from the positions: if x_ij > 0, the arc whose value is the probability of j above i has weight x_ij. The local value minus the value of an order is then the profit in that order. Distance from the value of each order alone is too little. One quoted pair with price 1/2 and weight one on one of its arcs has the local value 1/2 and the order values 0 and 1. It is at distance 1/2 from both, but a fair mixture of the two orders has this price.
- <a name="comparison-permutation-betting"></a>Permutation betting, in the section "Comparisons". The log says of Chen et al. (2007) and Agrawal et al. (2008) together that "pair betting and arbitrage detection are NP-hard". The hardness result is that of Chen, Fortnow, Nikolova and Pennock, for the auctioneer's problem with pair bets. Agrawal, Wang and Ye give a mechanism for bets on the positions of the candidates, and its marginal prices can be computed in polynomial time.

Companion page: https://mathdiscoveries.org/results/hidden-profit-under-consistent-local-rankings

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
