# How the Lean proof follows `proof.md`

The statements are those of `target.md`. This file goes through `proof.md` from start to end and names, for each lemma or
separate argument, the Lean theorem that proves it or the one that replaces it. "Replaced" means that Lean proves
something else that does the same work, and the entry says what that is. All names lie in the namespace
`ConsistentRankingLawsEveryFixedFractionBelowOne`, and the last column gives the file.

## The main differences

- **Finite Fourier sums.** The written proof integrates over the torus. Lean works with residues modulo `Θ = 2T` and with the
  characters `ee`. This is possible because `Θ` is larger than every count of ones, and because the equation `w = B z(x)`
  between integers holds exactly if it holds modulo `Θ` (`wval_eq_iff`). `Θ` is a power of two, so that `h` binary digits
  give each residue once. There are no integrals and no
  grid, and no rounding is needed.
- **Thresholds.** The written proof calls a frequency small if its distance to zero is at most `u/(2B)` or `u/(8B)`, with `u = P^(1-a)`. In Lean the
  distance of a residue to zero is a natural number (`dist0`), the threshold is `τ = P^(a+3)`, and a coordinate of a
  frequency is exceptional if twice its distance is above `τ`. A frequency is good if it has fewer than `J/s` exceptional
  coordinates in `I`, instead of at most `J/(2s)`.
- **The correction.** The written proof mixes in a law that is half uniform on a box and half uniform on the box points near `-AY`.
  Lean adds a nonnegative measure with two parts: a uniform part, and a part with the geometric weight `θ^|w|`, where `|w|` is the
  sum of the absolute values of `w = t + AY` and `θ = g/(g+1)` for `g = P^(a+2)`. The sum is then divided by its total mass.
  The number of box points near `-AY` is not needed.
- **One signed law on rankings.** The signed law on bits is moved to the rankings of all `n` names. Its restrictions to sets
  of at most `max(2, k)` names are nonnegative at the level `k`. It is then mixed with a small weight of the uniform law, and the
  restrictions of the mixed law are the consistent model.
- **All pairs are quoted.** The market of the Lean proof quotes every pair of names. The written proof quotes only the pairs
  with a nonzero coefficient. The portfolio has position zero in the additional pairs.
- **Six names.** The written proof lists the supporting inequalities of the polytope of rankings and, separately, the
  vertices of the region at level three. Lean uses one method for both: the directions from each listed point into the region are nonnegative
  combinations of directions to renamed listed points. For each matrix in the region and each score with zero diagonal
  coefficients, `PairIndex.exists_template_le` then gives a renamed listed point whose score is at most the score of that matrix.

## The setting and the constants

| step of `proof.md` | Lean | file |
|---|---|---|
| The coarse bounds that follow from the choice of `P` | Replaced by the list `Numbers` of the relations between the constants that the proof uses. `numbers_of_eq` proves them from the definitions with `X = 1000 a s B C q`, and `constants_numbers` applies this to `constants d` | `Numbers`, `Constants`, `Main` |
| `s ≥ 9` and `d ≤ 1 - 8/s` | `constants_s_bounds`, with the second bound in the form `8 ≤ s (1 - d)` | `Main` |
| Signed expectations are finite sums against real weights | All signed laws are real functions on finite types | |

## 1. A signed law for modular equations

| step of `proof.md` | Lean | file |
|---|---|---|
| The sets `S_l` from 24 permutations, each index used 24 times | `groupSet`. The rows are pairs of a permutation and a block | `Expander` |
| The chance that the entries of given rows lie in a given set | `card_permsInto_le` for one permutation, and the product over 24 permutations in the proof of `exists_not_into` | `Expander` |
| The union bound with ratio below `1/3` | `union_term_le` bounds the term for `j` rows by `(1/3)^j`, and `exists_not_into` sums the terms | `Expander` |
| Existence of the sets `S_l` | `exists_expander` | `Expander` |
| More than `2j` indices occur exactly once, and (1) | `card_supp_transposeRows` | `Expander` |
| The choice of `b` | `exists_bad_targets`. The mean of a product of factors `q` replaces the union bound: there is a `b` such that for every `x` at least `N` of the `4N` equations fail | `SignedLaw` |
| The choices may be taken lexicographically first | Not needed. The theorems state existence | |
| The law `σ` with the moments (2) | `sigma`, defined by the inversion formula. `sigma_eq` shows that the values are real, and `moment_eq` and `moment_apply` give the moments | `SignedLaw` |
| Uniqueness of the representation in (2) | `injOn_small` | `SignedLaw` |
| Total mass one and `∑ abs σ ≤ q^N` | `sum_sigma`, `abs_sigma_le_one`, `sum_abs_sigma_le` | `SignedLaw` |
| Functions of degree at most `r` | `LowDeg`, by the characters with at most `r` nonzero entries. `LowDeg.of_dep` and `LowDeg.sum` show that sums of functions of at most `r` coordinates have this form. The converse is not used | `SignedLaw` |
| Transitivity of the relation between characters | `moment_mul` | `SignedLaw` |
| (3) | `sum_sigma_mul_normSq_nonneg` | `SignedLaw` |
| Marginals on at most `r` coordinates are probabilities, and each equation holds almost surely | Replaced by `sum_sigma_mul_row`: a function of the left side of one row has the mean that it would have if the equation held | `SignedLaw` |
| The numbers `z_i(x)` | `reps`, with `reps_le` (at most `q`), `card_repsDep_le` and `reps_congr` (at most six coordinates) | `Forms` |
| (4), the lower bound for every integer vector | `le_sum_resid_sq`, where `resid` is the expression inside each square | `Forms` |
| (4), the mean zero | `resid_reps` and `sum_sigma_mul_resid` | `Forms` |

## 2. An integer matrix that spreads frequencies

| step of `proof.md` | Lean | file |
|---|---|---|
| The random columns | `drawSum`, `drawMatrix`, `sum_drawMatrix_mul`, `sum_drawMatrix_le` | `SpreadMatrix` |
| The contributions of the first hit are separated, so at most four choices work | Replaced by `card_multiplier_le_one`: at most one choice works, because twice the threshold times `K!` stays below the distance of `K! θ_i` | `SpreadMatrix` |
| The probability for one column | `card_drawSum_le`, by induction on the number of draws. `Numbers.exists_matrix` bounds it by `1/(32 s)` for the constants | `SpreadMatrix`, `Exposure` |
| The bound for a sum of independent indicators | Replaced by `card_many_le`, the exponential Markov inequality with base two | `SpreadMatrix` |
| The union over grid vectors and the rounding to the grid | Replaced by the union over all `Θ^M` residue vectors, in `exists_spread_matrix`. The needed inequality is the relation `h8` of `Numbers` | `SpreadMatrix`, `Constants` |
| Rows of large sum are set to zero, and (5) | `exists_spread_matrix`, and `Numbers.exists_matrix` for the constants | `SpreadMatrix`, `Exposure` |

## 3. Encoding with bits and every exposed marginal

| step of `proof.md` | Lean | file |
|---|---|---|
| The digits of `t_i + T` | `digitVal`, `digitVal_bijective` | `Correction` |
| The encoding is possible, and `w = t + AY` equals `B z(x)` | `wval`, `wval_eq_iff`, `sum_digits_eq`. The bound `B q + C P L/β < T` is the relation `h7` of `Numbers` | `Correction` |
| The law `ν` | `nuLaw`, and `sum_nuLaw_mul` for means of functions of `w` | `Correction` |
| The unexposed counts are independent binomials | `card_agree_counts`, `sum_agree_counts` | `Completions` |
| At least `3 J/s` groups have at least `L/s` unexposed bits | In the proof of `Numbers.mass_ge`, with `card_compl_eq_sum` | `Exposure`, `Completions` |
| The Fourier representation (7) | `sum_hatProd_eq` and Parseval's identity `sum_norm_hat_pi`, combined in `signed_mass_ge` | `ExposureBound`, `FourierBound` |
| The sum of squared differences of square roots of a binomial law | `sum_sq_sqrt_binom_sub_le` | `BinomialRoot` |
| The probability of one exceptional coordinate | `sum_norm_hat_far`, from `sum_norm_hat`, `hat_sub_shift` and `le_norm_ee_sub_one` | `FourierBound`, `Characters` |
| (8), the bad frequencies | `sum_bad_le`, and `bad_le` for the constants | `FourierBound`, `Numbers` |
| (9), two good points | `card_apart_lt` | `FourierBound` |
| (10), the size of `D_ω` | Replaced by `card_goodSet_le`, and `volume_le` for the constants. Divided by the number of all points, the size is at most `P^(-(a-14)M)`, instead of `P^(-(a-12)M)` | `FourierBound`, `Numbers` |
| (11), the Cauchy–Schwarz step | `signed_mass_ge` uses `sum_sq_average_le` twice. For the constants the bounds on the two normalized sums of squares are `P^(-(a-14)M)` (`volume_le`) and `P^(-(2a+200)M)` (`bad_le`) | `FourierBound`, `ExposureBound`, `Numbers` |
| (12), expansion and truncation | `exists_lowDeg_near_prod`, and `eta_le` for the constants. The factors are close to one by `norm_ee_sub_one_le` | `LowDegreeProduct`, `Numbers`, `Characters` |
| Integration preserves the degree | `LowDeg.sum` and `LowDeg.const_mul` | `SignedLaw` |
| The comparison of the squared moduli | `abs_sq_sub_sq_le`. The product `2 m n` is split with a parameter `ζ`, so no Cauchy–Schwarz inequality is needed for the cross term | `ExposureBound` |
| (6) | `signed_mass_ge`, and `Numbers.mass_ge` with `mass_error_le` for the constants | `ExposureBound`, `Exposure`, `Numbers` |

## 4. A single correction for all exposures

| step of `proof.md` | Lean | file |
|---|---|---|
| The law `ρ` and the number of box points near `-AY` | Replaced by `kapLaw` (see above). Its total mass is bounded in `sum_kapLaw_le`, and by `2 P^(-2M)` in `correction_le` | `Correction`, `Numbers` |
| (13), the large deviations | Replaced by `sum_agree_exp_le` and `card_deviation_le`, by a sum over sign vectors. At the threshold `M P^(a+2)`, twice the threshold of (13), `tail_le` gives the bound `1/(2 P^M P^((2a+6)M))` for the constants, instead of the bound in (13) | `Completions`, `Numbers`, `FixedSize` |
| The case near the conditional center and the case far from it | The two cases in the proof of `completion_nonneg`. `near_le` compares the geometric weight with (6) | `Correction`, `Numbers` |
| All conditional masses are nonnegative | `completion_nonneg` | `Correction` |
| Sums over unwanted digits, and the laws on small sets of bits | `sum_agree_nonneg` | `FixedSize` |
| The laws agree on intersections | They are marginals of one signed law. For rankings this is `consistentModel_of_signed` | `SignedModel` |

## 5. A bounded quadratic cost

| step of `proof.md` | Lean | file |
|---|---|---|
| The affine forms in the bits | `bitConst`, `bitCoef`, `affine_bits` | `BitForms` |
| Each form has norm at most `R` | `norm_bits_le` | `BitForms` |
| (14) | In the proof of `exists_profit_of_numbers`. The cost is bounded at each bit vector by `4 N R²`, with `abs_affine_le`, instead of through the norm of the polynomial | `FixedSize` |
| At most `U` bits in each square, at most `V` squares for each bit | `card_used_le`, `card_forms_le` | `BitForms` |
| The sum of the coefficients of the monomials with a given bit is at most `H` | Replaced by a step in the proof of `abs_compared_sub_le`. The linear terms cancel there, and the absolute coefficients of the products that contain a given bit have sum at most `V R² = H` | `Gadget` |
| Greedy colouring | `exists_colouring` | `Gadget` |

## 6. Realizing the cost by comparisons

Colours and anchors are counted from `0` in Lean. A name of colour `j` has its two places after the anchors `j` and `c + j`.

| step of `proof.md` | Lean | file |
|---|---|---|
| Names, anchors, intended placements, ties | `slotOf`, `Ranking.ofSlot`, and the choice of the names in the proof of `exists_profit_of_bits` | `Realize`, `Gadget` |
| `X_i`, the replaced products, `Q_0` | `bitOf`, `pairTerm`, `compared`. The multilinear form of a square is `sq_affine` | `Gadget` |
| If the anchors are in order, `D_i` is the indicator of a wrong placement | `penalty`, `penalty_cases` | `Gadget` |
| The replacement is exact for two names without penalty | `product_eq` | `Gadget` |
| Every incorrect product has error at most one | `abs_pairTerm_sub_le` | `Gadget` |
| `Q_0 + H ∑ D_i ≥ Q(X)` for ordered anchors | `abs_compared_sub_le` | `Gadget` |
| The norm is at most `Z N` | `hasNorm_compared`, `hasNorm_penalty` | `Gadget` |
| The final score is at least `N` in every ranking, equals `Q` on intended placements, and has norm at most `W N` | In the proof of `exists_profit_of_bits` | `Realize` |

## 7. All sufficiently large market sizes

| step of `proof.md` | Lean | file |
|---|---|---|
| The choice of `N`, and `N ≥ N_0` | In the proof of `hidden_profit_explicit`, with `constants_N₀` | `Main` |
| `h ≤ P L / s` | The second part of `numbers_of_eq`, in the stronger form `s h ≤ P` | `Constants` |
| `k ≤ (1 - 4/s) J L`, also for `max(2, k)` | `level_bound`, by a direct computation that does not state the bound `n ≤ (1 + 3/s) J L` | `Constants` |
| The laws on groups of names, their restrictions, and names that are absent | `sum_mul_nonneg_of_agree` and `Ranking.ofSlot_toSubset`: the restriction to a set of names depends only on the bits in the set | `Correction`, `Gadget` |
| The expected score | `sum_mul_score` and the proof of `exists_profit_of_bits` | `SignedModel`, `Realize` |
| Mixing with the uniform law, prices strictly between `0` and `1` | `exists_profit_of_mixed_score`, with `signedProb_uniform_pos` | `SignedModel` |
| Opposite orientations, `Λ > 0`, and the portfolio | `sum_sum_eq_sum_lt` and `exists_profit_of_mixed_score` | `SignedModel` |
| The profit `1/(2W)` | `exists_profit_of_score`, `exists_profit_of_bits`, `exists_profit_of_numbers` | `SignedModel`, `Realize`, `FixedSize` |
| The theorem, and its consequences in `target.md` | `hidden_profit_explicit`, `hidden_profit_pos`, `limiting_envelope_pos`, `no_threshold_below_one` | `Main` |

## The directed cycle

| step of `proof.md` | Lean | file |
|---|---|---|
| `d_ik ≤ d_ij + d_jk` from the laws on three names | `pairProb_triangle` | `Pairs` |
| The two bounds on `η`, at every level from three on | `pairProb_path`, `pairProb_path'`, `directedCycle_necessary` | `Cycle` |
| The interval is sufficient even globally | `cyclePerm_forward`, `directedCycle_sufficient`. One law on the rankings of all names gives a model at every level | `Cycle` |
| `n = 3`, level two | `consistentModel_two`: every market has a consistent model at level two | `Pairs` |
| The statements of `target.md` | `directed_cycle_iff`, `directed_triangle_admissible` | `Cycle` |

## Exact values through six names

Lean uses the probability that the name with the larger index finishes above the other. This is the coordinate `x_ij` of the
written proof. The computations are run by the kernel, as `decide +kernel`, on integer lists in `TemplateData.lean`.

| step of `proof.md` | Lean | file |
|---|---|---|
| The linear program bounds the profit from above | Replaced by `iInf_profit_le_of_value`: a bound for every linear score at a matrix near the prices bounds the guaranteed profit | `SmallUpper` |
| The bound is convex in `x` | Not needed. `PairIndex.exists_template_le` compares each score with zero diagonal coefficients at a matrix in the region with its value at some renamed listed point | `Templates` |
| Boundary prices in lower certificates | `exists_profit_of_mixed_score` mixes with the uniform law. For the triangle the price `η > 0` tends to zero | `SignedModel`, `SmallLower` |
| The supremum is at least zero | `single_contract`, `GStar_nonneg` | `Guaranteed` |
| Cone enumeration rule: starting cone, cut, adjacency test, extreme rays of the new cone | `IsRayList.step` proves one step for cones in a real vector space. `inCone_run` proves that the integer program `runRays` is correct, with `runState_base` for the starting cone. The induction on the number of inequalities that are not tight replaces the argument with faces and slices | `DoubleDescription`, `ConeRun` |
| Tight rows as bit masks | `adjacentMasks`, `RunState.adjacent_iff` | `ConeRun` |
| The cone is full-dimensional and pointed | Replaced by `baseCheck`: the first rows have a dual basis | `ConeRun` |
| The table of extreme rays of the supporting cone | Replaced. For `n = 6` the 21 rows of the last two columns are listed in `largeRows`, and `certSixLarge_leads`, with the starting cone of `certSixLarge_base`, shows that all directions from the identity ranking that satisfy the triangle rows and these rows are combinations of directions to rankings. For `n = 5` the triangle rows are enough (`certFive_check`). The numbers of extreme rays for `n = 3, 4, 5` are not needed | `CheckSixLarge`, `CheckFive` |
| Redundant rows can be dropped | Replaced by lists of rows in the certificates. Each listed row is a triangle row or one of the 21 rows (`certSixLarge_rows`), and no completeness of the list is needed | `CheckSixLarge` |
| The larger rows are valid for all rankings | `largeRows_nonneg_check_first`, `largeRows_nonneg_check_rest`, `largeRows_nonneg` | `CheckRankings`, `CheckRankingsRest`, `SmallLarge` |
| Three names without a pair in the support of each larger row | `largeRows_independent_check` | `CheckRankings` |
| The inequalities after all relabelings suffice for membership in `O_n` | Replaced by `exists_ranking_five` and `exists_ranking_six`: every linear score has a ranking whose value is at most the value at the given point | `SmallUpper` |
| Level two, the upper bound: move the coordinates into `[1/3, 2/3]` | `clip`, `abs_clip_sub`, `largeRows_clip_check`, `clip_mem_largeSet`, `GStar_six_two_le` | `SmallLarge`, `CheckRankings` |
| Level two, the lower bound: the directed triangle | `shortTriangle`, `one_third_sub_le`, `one_third_le` | `SmallLower` |
| Level three, `n ≤ 5` | `exists_ranking_five`, `GStar_five_three`, and the monotonicity rules `GStar_anti` and `GStar_mono` | `SmallUpper`, `SmallLarge`, `Pairs` |
| Six names at level four: the law with three independent insertions | `gluedLaw`, `gluedLaw_pairProb`, `pairProb_mem_largeSet`, `GStar_six_four` | `Gluing`, `SmallLarge` |
| `n = 2` | `GStar_self` | `Guaranteed` |
| The feasible region at level three, necessity | `pairProb_mem_triangleSet` | `SmallUpper` |
| The feasible region, sufficiency on three names | Not needed for the upper bound, which holds on the whole region. For the lower bound `fence_marginal` shows directly that the restrictions of a signed law to sets of at most three names are nonnegative | `SmallLower` |
| The four vertices and their orbits | `templatesSix`, `exists_template_six` | `TemplateData`, `SmallUpper` |
| Completeness of the vertex list | Replaced by `certSixZero_check`, `certSixOne_check`, `certSixTwo_check`, `certSixThree_check`: from each of the four matrices all rays lead to renamed copies of the four. `exists_template_le` concludes without the edge graph. It is not proved that the matrices are vertices | `CheckSixZero`, `CheckSixRest`, `Templates` |
| The mixtures of rankings with errors at most `0`, `1/22`, `1/18`, `1/22` | `mixturesSix_check`, with the bound `1/18` for all four, `exists_ranking_near`, `exists_ranking_six_near`, `GStar_six_three_le` | `CheckSixRest`, `SmallUpper`, `SmallLarge` |
| The lower certificate for `(6, 3)`: prices | Replaced by `fenceLaw`, a signed law on four rankings. `fence_mean_check` checks the total score `-3` with doubled weights, and the proof of `fence_profit` derives the mean `-3/2` | `SmallLower` |
| The lower certificate: the score is at least `-1`, and its norm is nine | `fence_score_check`, a test of all rankings, in place of the count of diagonal and off-diagonal events. The norm is computed in the proof of `fence_profit` | `SmallLower` |
| The lower bound `1/18` | `fence_profit`, `one_eighteenth_le` | `SmallLower` |
| The table in `target.md` | `exact_values_up_to_six` | `SmallSizes` |

## The upper bound for every size

| step of `proof.md` | Lean | file |
|---|---|---|
| The law with a core `A` and independent insertions | `armWeight`, `familyWeight`, `glue`, `gluedLaw` | `Gluing` |
| The pair probabilities are the prices for pairs that meet `A` | `gluedLaw_above` | `Gluing` |
| The bound for one core | `iInf_profit_le_errors`, `iInf_profit_le_core` | `Gluing` |
| The average over all cores | `card_cores_missing`, `choose_core_identity` | `Gluing` |
| The statement of `target.md` | `gluing_upper_bound` | `Gluing` |
