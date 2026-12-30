/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData

/-!
# Kernel test: six names, the other templates

The cones of the triangle inequalities at the three templates that are not rankings, and the mixtures of rankings near all
four templates.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem certSixOne_check : certSixOne.check 6 15 pairsSix templatesSix = true := by decide +kernel

theorem certSixTwo_check : certSixTwo.check 6 15 pairsSix templatesSix = true := by decide +kernel

theorem certSixThree_check : certSixThree.check 6 15 pairsSix templatesSix = true := by decide +kernel

theorem mixturesSix_check : ((List.range 4).all fun r =>
    mixtureCheck 6 pairsSix identitySix (templatesSix.getD r []) (mixturesSix.getD r [])) = true := by decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
