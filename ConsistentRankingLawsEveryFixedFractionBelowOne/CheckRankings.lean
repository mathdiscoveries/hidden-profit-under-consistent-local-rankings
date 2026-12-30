/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData
public import ConsistentRankingLawsEveryFixedFractionBelowOne.PermLists

/-!
# Kernel test: the first larger rows and all rankings

Each of the first eleven larger rows is nonnegative at every ranking of six names. For each of the 21 larger rows, some
three names have no pair among them in its support, and the sum of its entries is nonnegative if negative entries count
twice.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem largeRows_nonneg_check_first : ((permLists 6 (List.range 6)).all fun p =>
    (largeRows.take 11).all fun r => decide (0 ≤ dot r (turned pairsSix identitySix p))) = true := by decide +kernel

theorem largeRows_independent_check : (largeRows.all fun r => (List.range 6).any fun a => (List.range 6).any fun b =>
    (List.range 6).any fun c => decide (a < b) && decide (b < c) && (List.range 15).all fun e =>
      decide (r.getD e 0 = 0) || !((decide ((pairsSix.getD e (0, 0)).1 ∈ [a, b, c])) &&
        (decide ((pairsSix.getD e (0, 0)).2 ∈ [a, b, c])))) = true := by decide +kernel

/-- The sum of a row in which negative entries count twice is nonnegative. -/
theorem largeRows_clip_check : (largeRows.all fun r => decide (r.length = 15) && decide (0 ≤ (r.map fun x =>
    if 0 ≤ x then x else 2 * x).sum)) = true := by decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
