/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData

/-!
# Kernel test: five names

The cone of the triangle inequalities at the identity ranking of five names.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem certFive_check : certFive.check 5 10 pairsFive [identityFive] = true := by decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
