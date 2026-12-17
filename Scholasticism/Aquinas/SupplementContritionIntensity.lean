import Scholasticism.Aquinas.SupplementContritionSpecification

namespace Aquinas.Supplement

/-- ST Suppl. 3.1. A visible wound (objection 1). -/
theorem felt_bodily_injury_can_outrank_sin_on_the_scale_of_exterior_sensation
    (E : Type)
    (wound sin : E)
    (feltInjury pain : E → Nat)
    (sense : feltInjury sin < feltInjury wound)
    (proposedMeasure : ∀ x y, feltInjury x < feltInjury y → pain x < pain y)
    : pain sin < pain wound := proposedMeasure sin wound sense

/-- ST Suppl. 3.1. An inference from tears (objection 2). -/
theorem ranking_tears_as_a_measure_of_all_sorrow_would_make_bereavement_outrank_tearless_contrition
    (E : Type)
    (penitence bereavement : E)
    (tears sorrow : E → Nat)
    (manifestation : tears penitence < tears bereavement)
    (proposedIndex : ∀ x y, tears x < tears y → sorrow x < sorrow y)
    : sorrow penitence < sorrow bereavement := proposedIndex penitence bereavement manifestation

/-- ST Suppl. 3.1. Joy mixed with repentance (objection 3). -/
theorem an_argument_from_mixed_joy_requires_the_joy_to_be_contrary_to_the_sorrow_itself
    (E : Type)
    (repentance : E)
    (includesJoy contraryJoy reducesSorrow : E → Prop)
    (hopeOfPardon : includesJoy repentance)
    (blanketOpposition : ∀ x, includesJoy x → contraryJoy x)
    (attenuation : ∀ x, contraryJoy x → reducesSorrow x)
    : reducesSorrow repentance := attenuation repentance (blanketOpposition repentance hopeOfPardon)

/-- ST Suppl. 3.1. Preference under an imagined penalty (objection 4). -/
theorem the_proposed_test_of_maximal_displeasure_requires_a_preference_for_every_punishment_over_sin
    (E : Type)
    (penitent : E)
    (ranksFaultWorst prefersEveryPain : E → Prop)
    (test : ∀ x, ranksFaultWorst x → prefersEveryPain x)
    (apparentPreference : ¬ prefersEveryPain penitent)
    : ¬ ranksFaultWorst penitent := fun h => apparentPreference (test penitent h)

/-- ST Suppl. 3.1. Sorrow founded in love (contrary argument 1). -/
theorem a_sorrow_rooted_in_the_greatest_love_is_greatest_under_the_proposed_ordering
    (E : Type)
    (charity : E)
    (loveDegree sorrowAtOpposite : E → Nat)
    (maximal : ∀ x, loveDegree x ≤ loveDegree charity)
    (orderRule : ∀ x y, loveDegree x ≤ loveDegree y → sorrowAtOpposite x ≤ sorrowAtOpposite y)
    : ∀ x, sorrowAtOpposite x ≤ sorrowAtOpposite charity := fun x => orderRule x charity (maximal x)

/-- ST Suppl. 3.1. Fault and punishment as evils (contrary argument 2). -/
theorem rational_sorrow_is_greater_for_the_greater_evil_under_the_given_measure
    (E : Type)
    (fault penalty : E)
    (evilDegree dueSorrow : E → Nat)
    (moralComparison : evilDegree penalty < evilDegree fault)
    (dueMeasure : ∀ x y, evilDegree x < evilDegree y → dueSorrow x < dueSorrow y)
    : dueSorrow penalty < dueSorrow fault := dueMeasure penalty fault moralComparison

/-- ST Suppl. 3.1. Two modes of apprehending harm (reply 1). -/
theorem external_unawareness_of_an_injury_is_compatible_with_rational_recognition
    (E : Type)
    (fault : E)
    (externallySensed rationallyJudged : E → Prop)
    (exterior : ¬ externallySensed fault)
    (interior : rationallyJudged fault)
    : ¬ (∀ x, rationallyJudged x → externallySensed x) := fun h => exterior (h fault interior)

/-- ST Suppl. 3.1. How tears arise (reply 2). -/
theorem a_bodily_sign_tracks_sensitive_affection_more_immediately_than_rational_displeasure
    (E : Type)
    (spiritual sensible : E)
    (immediacy tears : E → Nat)
    (mediation : immediacy spiritual < immediacy sensible)
    (expression : ∀ x y, immediacy x < immediacy y → tears x < tears y)
    : tears spiritual < tears sensible := expression spiritual sensible mediation

/-- ST Suppl. 3.1. Joy in the operation (reply 3). -/
theorem joy_at_the_rightful_act_is_distinct_from_approval_of_its_sinful_object
    (E : Type)
    (act fault : E)
    (delightsIn rejects : E → Prop)
    (properJoy : delightsIn act)
    (displeasure : rejects fault)
    (incompatibility : ∀ x, rejects x → ¬ delightsIn x)
    : delightsIn act ∧ ¬ delightsIn fault := ⟨properJoy, incompatibility fault displeasure⟩

/-- ST Suppl. 3.1. Respects under which an evil is disliked (reply 4). -/
theorem offense_against_god_loss_of_union_and_indirect_self_harm_form_an_order_of_displeasure
    (indirectHarm separation divineOffense : Nat)
    (byReasonOfLoss : indirectHarm < separation)
    (charity : separation < divineOffense)
    : indirectHarm < divineOffense := Nat.lt_trans byReasonOfLoss charity

/-- ST Suppl. 3.2. The interpretation of ascetical expressions (objection 1). -/
theorem the_argument_from_extreme_ascetical_language_requires_an_unqualified_practical_endorsement
    (E : Type)
    (extremeGrief : E)
    (takenAsPraiseworthy excessive : E → Prop)
    (literalReading : takenAsPraiseworthy extremeGrief)
    (moralMeasure : ∀ x, takenAsPraiseworthy x → ¬ excessive x)
    : ¬ excessive extremeGrief := moralMeasure extremeGrief literalReading

/-- ST Suppl. 3.2. The source in charity (objection 2). -/
theorem unrestricted_charity_is_relevant_to_the_sorrow_that_shares_its_formal_measure
    (E : Type)
    (rationalSorrow : E)
    (proportionedToCharity excessiveUnderThisAspect : E → Prop)
    (sourceOfSorrow : proportionedToCharity rationalSorrow)
    (bound : ∀ x, proportionedToCharity x → ¬ excessiveUnderThisAspect x)
    : ¬ excessiveUnderThisAspect rationalSorrow := bound rationalSorrow sourceOfSorrow

/-- ST Suppl. 3.2. Excess and deficiency (contrary argument 1). -/
theorem a_sensitive_affection_can_exceed_the_measure_of_a_moral_virtue
    (actualIntensity fittingLimit : Nat)
    (excess : fittingLimit < actualIntensity)
    : ¬ actualIntensity ≤ fittingLimit := Nat.not_le_of_gt excess

/-- ST Suppl. 3.2. Interpreting Anselm and Augustine (reply 1). -/
theorem acknowledging_a_desert_does_not_amount_to_willing_its_physical_execution
    (E : Type)
    (penalty : E)
    (acknowledgesDesert willsExecution : E → Prop)
    (judgmentOfDesert : acknowledgesDesert penalty)
    (noIntention : ¬ willsExecution penalty)
    : ¬ (∀ x, acknowledgesDesert x → willsExecution x) := fun h => noIntention (h penalty judgmentOfDesert)

/-- ST Suppl. 3.2. Two arguments with different scopes (reply 2). -/
theorem the_assessment_of_excess_is_indexed_to_the_power_in_which_the_sorrow_occurs
    (E : Type)
    (reason sense : E)
    (canBeExcessive : E → Prop)
    (rationalBoundlessness : ¬ canBeExcessive reason)
    (bodilyLimit : canBeExcessive sense)
    : reason ≠ sense := fun h => rationalBoundlessness (h ▸ bodilyLimit)

/-- ST Suppl. 3.3. Jerome’s praise of Paula (objection 1). -/
theorem paulas_praise_would_imply_equal_sorrow_only_if_the_comparator_were_her_own_grief_for_grave_faults
    (herLesser comparisonGrief herGraver : Nat)
    (reportedComparison : herLesser = comparisonGrief)
    (proposedReferent : comparisonGrief = herGraver)
    : herLesser = herGraver := reportedComparison.trans proposedReferent

/-- ST Suppl. 3.3. One act and one overall intensity (objection 2). -/
theorem one_single_intensity_cannot_be_unequal_to_itself_at_the_same_instant
    (E : Type)
    (act : E)
    (overallIntensity : E → Nat)
    (low high : Nat)
    (firstAttribution : overallIntensity act = low)
    (secondAttribution : overallIntensity act = high)
    : low = high := firstAttribution.symm.trans secondAttribution

/-- ST Suppl. 3.3. The feature shared by mortal sins (objection 3). -/
theorem equal_aversion_would_determine_equal_sorrow_if_it_were_the_only_relevant_input
    (E F : Type)
    (first second : E)
    (turnsAway : E → F)
    (sorrowByAversion : F → Nat)
    (commonFeature : turnsAway first = turnsAway second)
    : sorrowByAversion (turnsAway first) = sorrowByAversion (turnsAway second) := congrArg sorrowByAversion commonFeature

/-- ST Suppl. 3.3. The measure drawn from satisfaction (contrary argument 1). -/
theorem differentiated_satisfaction_provides_a_measure_for_differentiated_penitential_sorrow
    (E : Type)
    (first second : E)
    (owedSatisfaction chosenSorrow : E → Nat)
    (difference : owedSatisfaction first < owedSatisfaction second)
    (proportion : ∀ x y, owedSatisfaction x < owedSatisfaction y → chosenSorrow x < chosenSorrow y)
    : chosenSorrow first < chosenSorrow second := proportion first second difference

/-- ST Suppl. 3.3. Avoidance and subsequent sorrow (contrary argument 2). -/
theorem a_stronger_reason_to_avoid_a_fault_gives_a_stronger_reason_for_regret_under_the_proposed_correspondence
    (E : Type)
    (lesser greater : E)
    (reasonToAvoid reasonForRegret : E → Nat)
    (comparativeDuty : reasonToAvoid lesser < reasonToAvoid greater)
    (retrospective : ∀ x y, reasonToAvoid x < reasonToAvoid y → reasonForRegret x < reasonForRegret y)
    : reasonForRegret lesser < reasonForRegret greater := retrospective lesser greater comparativeDuty

/-- ST Suppl. 3.3. The missing comparator (reply 1). -/
theorem paulas_sorrow_for_lesser_faults_can_match_others_sorrow_for_grave_faults_without_flattening_her_own_scale
    (herLesser othersGraver herGraver : Nat)
    (comparison : herLesser = othersGraver)
    (herOwnOrder : herLesser < herGraver)
    : othersGraver < herGraver := comparison ▸ herOwnOrder

/-- ST Suppl. 3.3. Virtual distinctions in one movement (reply 2). -/
theorem one_general_act_can_include_different_relations_to_two_faults
    (E F : Type)
    (act : E)
    (lesser greater : F)
    (implicitWeight : E → F → Nat)
    (differential : implicitWeight act lesser < implicitWeight act greater)
    : lesser ≠ greater := fun h => Nat.ne_of_lt differential (congrArg (implicitWeight act) h)

/-- ST Suppl. 3.3. The degree of separation (reply 3). -/
theorem an_equal_loss_of_grace_is_compatible_with_unequal_disorder
    (E : Type)
    (first second : E)
    (losesGrace : E → Prop)
    (disorder : E → Nat)
    (one : losesGrace first)
    (another : losesGrace second)
    (disparity : disorder first < disorder second)
    : (losesGrace first ∧ losesGrace second) ∧ disorder first ≠ disorder second := ⟨⟨one, another⟩, Nat.ne_of_lt disparity⟩

end Aquinas.Supplement
