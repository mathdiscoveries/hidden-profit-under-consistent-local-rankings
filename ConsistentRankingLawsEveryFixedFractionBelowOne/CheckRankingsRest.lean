/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData
public import ConsistentRankingLawsEveryFixedFractionBelowOne.PermLists

/-!
# Kernel test: the remaining larger rows and all rankings

Each of the last ten larger rows is nonnegative at every ranking of six names.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem largeRows_nonneg_check_rest : ((permLists 6 (List.range 6)).all fun p =>
    (largeRows.drop 11).all fun r => decide (0 ≤ dot r (turned pairsSix identitySix p))) = true := by decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
