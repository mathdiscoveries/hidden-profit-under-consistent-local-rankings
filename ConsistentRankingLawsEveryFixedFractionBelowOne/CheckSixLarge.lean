/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.TemplateData

/-!
# Kernel test: six names, all supporting inequalities

The cone of the triangle inequalities and the larger inequalities at the identity ranking of six names. All its rays lead
to rankings.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


theorem certSixLarge_base :
    baseCheck 15 certSixLarge.base certSixLarge.dual certSixLarge.weights certSixLarge.factor = true := by decide +kernel

theorem certSixLarge_leads : raysLead 6 pairsSix [identitySix] certSixLarge.template
    (runRays certSixLarge.rows 15 (baseRays certSixLarge.base certSixLarge.dual)) certSixLarge.leads = true := by
  decide +kernel

/-- Each row is a triangle row at the identity ranking or one of the larger rows. -/
theorem certSixLarge_rows : ((certSixLarge.base ++ certSixLarge.rows).all fun r =>
    isTightRow 6 pairsSix (turned pairsSix identitySix (List.range 6)) r || largeRows.contains r) = true := by
  decide +kernel

end ConsistentRankingLawsEveryFixedFractionBelowOne
