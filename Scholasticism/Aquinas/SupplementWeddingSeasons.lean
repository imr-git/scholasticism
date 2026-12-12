import Scholasticism.Aquinas.SupplementDispensationAndPrecepts

namespace Aquinas.Supplement

/-- ST Suppl. 64.10. Why the rule differs among sacraments (objection 1). -/
theorem the_permission_to_celebrate_other_sacraments_at_a_time_reaches_weddings_only_if_all_sacraments_share_the_same_celebratory_circumstances
    (E : Type)
    (wedding other : E)
    (sacrament allowedAtTime : E → Prop)
    (otherCase : sacrament other ∧ allowedAtTime other)
    (nuptialCase : sacrament wedding)
    (uniformity : ∀ x y, sacrament x → sacrament y → allowedAtTime x → allowedAtTime y)
    : allowedAtTime wedding := uniformity other wedding otherCase.1 nuptialCase otherCase.2

/-- ST Suppl. 64.10. The proposed comparison in degree (objection 2). -/
theorem the_objection_from_a_marital_request_requires_an_ordering_of_the_two_cases_by_the_kind_of_distraction_relevant_to_the_rule
    (E : Type)
    (wedding request : E)
    (degreeOfDistraction : E → Nat)
    (permitted : E → Prop)
    (allegedOrdering : degreeOfDistraction wedding ≤ degreeOfDistraction request)
    (grantedCase : permitted request)
    (downwardRule : ∀ x y, degreeOfDistraction x ≤ degreeOfDistraction y → permitted y → permitted x)
    : permitted wedding := downwardRule wedding request allegedOrdering grantedCase

/-- ST Suppl. 64.10. Disciplinary and invalidating statutes (objection 3). -/
theorem continued_validity_excludes_a_time_restriction_only_if_every_infringement_of_a_statute_is_diriment
    (E : Type)
    (union : E)
    (violatesStatute invalid : E → Prop)
    (bondRemains : ¬ invalid union)
    (proposedUniformity : ∀ x, violatesStatute x → invalid x)
    : ¬ violatesStatute union := fun h => bondRemains (proposedUniformity union h)

/-- ST Suppl. 64.10. The times distinguished in Ecclesiastes (contrary argument 1). -/
theorem a_time_for_embracing_and_a_time_for_abstention_exclude_a_uniform_rule_for_every_time_on_the_contrarys_reading
    (T : Type)
    (first second : T)
    (fittingTime : T → Prop)
    (firstTime : fittingTime first)
    (secondTime : ¬ fittingTime second)
    : (∃ t, fittingTime t) ∧ ¬ (∀ t, fittingTime t) := ⟨⟨first, firstTime⟩, fun h => secondTime (h second)⟩

inductive CalendarForWeddings where
  | adventToEpiphany | septuagesimaToEasterOctave | beforeAscensionToPentecostOctave | outsideThosePeriods
def seasonalObstacleToCelebration : CalendarForWeddings → Bool
  | .outsideThosePeriods => false
  | _ => true
theorem the_three_named_liturgical_periods_and_only_these_form_the_stated_seasonal_obstacle
    (season : CalendarForWeddings) :
    seasonalObstacleToCelebration season = true ↔ season ≠ .outsideThosePeriods := by
  cases season <;> simp [seasonalObstacleToCelebration]

/-- ST Suppl. 64.10. The circumstance of public celebration (reply 1). -/
theorem a_distinctive_feature_of_celebrating_a_wedding_blocks_the_inference_from_other_sacramental_celebrations
    (E : Type)
    (nuptials other : E)
    (customaryPublicRejoicing : E → Prop)
    (weddingCelebration : customaryPublicRejoicing nuptials)
    (differentOccasion : ¬ customaryPublicRejoicing other)
    : nuptials ≠ other := fun h => differentOccasion (h ▸ weddingCelebration)

/-- ST Suppl. 64.10. A comparison of different distractions (reply 2). -/
theorem the_reply_reverses_the_objections_estimate_of_relative_distraction
    (E : Type)
    (nuptials privateRequest : E)
    (distraction : E → Nat)
    (assessment : distraction privateRequest < distraction nuptials)
    : ¬ distraction nuptials ≤ distraction privateRequest := Nat.not_le_of_gt assessment

/-- ST Suppl. 64.10. Lombard’s direction to separate (reply 3). -/
theorem a_temporary_penitential_separation_is_compatible_with_sacramental_validity_when_time_is_not_an_essential_condition
    (E : Type)
    (marriage : E)
    (atForbiddenTime temporarySeparation essentialsPresent valid : E → Prop)
    (timing : atForbiddenTime marriage)
    (discipline : ∀ x, atForbiddenTime x → temporarySeparation x)
    (essence : essentialsPresent marriage)
    (validity : ∀ x, essentialsPresent x → valid x)
    : temporarySeparation marriage ∧ valid marriage := ⟨discipline marriage timing, validity marriage essence⟩

end Aquinas.Supplement
