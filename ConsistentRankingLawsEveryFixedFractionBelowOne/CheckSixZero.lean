/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData

/-!
# Kernel test: six names, first template

The cone of the triangle inequalities at the identity ranking of six names. Some of its rays lead to matrices that are
not rankings.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem certSixZero_check : certSixZero.check 6 15 pairsSix templatesSix = true := by decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
