import Scholasticism.Aquinas.SupplementOrdersAcrossASeparation

namespace Aquinas.Supplement

/-- ST Suppl. 39.1. Women prophets (objection 1). -/
theorem a_woman_prophet_supports_the_proposed_transfer_to_priesthood_only_if_the_two_offices_share_eligibility
    (E : Type)
    (prophet : E)
    (woman propheticGift eligibleForPriesthood : E → Prop)
    (scripturalCase : woman prophet ∧ propheticGift prophet)
    (comparison : ∀ x, propheticGift x → eligibleForPriesthood x)
    : ∃ x, woman x ∧ eligibleForPriesthood x := ⟨prophet, scripturalCase.1, comparison prophet scripturalCase.2⟩

/-- ST Suppl. 39.1. Deborah and the rule of an abbess (objection 2). -/
theorem the_leadership_of_deborah_and_the_abbess_tests_an_exclusion_based_on_incapacity_for_any_leadership
    (E : Type)
    (deborah : E)
    (woman exercisesLeadership : E → Prop)
    (judges : woman deborah ∧ exercisesLeadership deborah)
    : ¬ (∀ x, woman x → ¬ exercisesLeadership x) := fun h => h deborah judges.1 judges.2

/-- ST Suppl. 39.1. A power founded in the soul (objection 3). -/
theorem a_common_spiritual_capacity_yields_the_same_eligibility_only_if_the_sign_has_no_independent_condition
    (E : Type)
    (first second : E)
    (holdsSpiritualCapacity receivesOrders : E → Prop)
    (shared : holdsSpiritualCapacity first ∧ holdsSpiritualCapacity second)
    (completeCriterion : ∀ x, receivesOrders x ↔ holdsSpiritualCapacity x)
    : receivesOrders first ↔ receivesOrders second := ⟨fun _ => (completeCriterion second).mpr shared.2, fun _ => (completeCriterion first).mpr shared.1⟩

/-- ST Suppl. 39.1. How the contrary reads First Timothy (contrary argument 1). -/
theorem the_teaching_restriction_in_first_timothy_is_applied_to_ordinations_through_an_assumption_about_office
    (E : Type)
    (candidate : E)
    (candidateInCitedRestriction permittedPublicTeaching mayReceiveOrders : E → Prop)
    (classification : candidateInCitedRestriction candidate)
    (citedReading : ∀ x, candidateInCitedRestriction x → ¬ permittedPublicTeaching x)
    (officeLink : ∀ x, mayReceiveOrders x → permittedPublicTeaching x)
    : ¬ mayReceiveOrders candidate := fun h => citedReading candidate classification (officeLink candidate h)

/-- ST Suppl. 39.1. The status of a preliminary observance (contrary argument 2). -/
theorem the_tonsure_rule_can_establish_a_disciplinary_bar_without_demonstrating_sacramental_invalidity
    (E : Type)
    (candidate : E)
    (eligibleForTonsure ordinarilyPromotable : E → Prop)
    (historicalDiscipline : ¬ eligibleForTonsure candidate)
    (priorObservance : ∀ x, ordinarilyPromotable x → eligibleForTonsure x)
    : ¬ ordinarilyPromotable candidate := fun h => historicalDiscipline (priorObservance candidate h)

/-- ST Suppl. 39.1. Spiritual gifts and sacramental signification (reply 1). -/
theorem a_woman_can_receive_prophecy_without_satisfying_the_historical_authors_distinct_account_of_the_ordinal_sign
    (E : Type)
    (prophet : E)
    (woman propheticGift qualifiesUnderOrdinalSign : E → Prop)
    (prophecy : woman prophet ∧ propheticGift prophet)
    (historicalSignClaim : ¬ qualifiesUnderOrdinalSign prophet)
    : (∃ x, woman x ∧ propheticGift x) ∧ ¬ (∀ x, propheticGift x → qualifiesUnderOrdinalSign x) := ⟨⟨prophet, prophecy⟩, fun h => historicalSignClaim (h prophet prophecy.2)⟩

/-- ST Suppl. 39.1. The two examples of leadership (reply 2). -/
theorem leadership_by_delegation_or_in_temporal_affairs_does_not_by_itself_identify_the_priestly_office
    (E : Type)
    (abbess deborah : E)
    (delegatedLeads temporalLeads holdsPriestlyOffice : E → Prop)
    (abbessCase : delegatedLeads abbess ∧ ¬ holdsPriestlyOffice abbess)
    (deborahCase : temporalLeads deborah ∧ ¬ holdsPriestlyOffice deborah)
    : ¬ (∀ x, delegatedLeads x → holdsPriestlyOffice x) ∧ ¬ (∀ x, temporalLeads x → holdsPriestlyOffice x) := ⟨fun h => abbessCase.2 (h abbess abbessCase.1), fun h => deborahCase.2 (h deborah deborahCase.1)⟩

/-- ST Suppl. 39.2. The ages in the canons (objection 1). -/
theorem a_canonical_age_restriction_proves_invalidity_only_if_all_canonical_requisites_are_constitutive
    (E : Type)
    (candidate : E)
    (minimumAgeMet validlyReceives : E → Prop)
    (belowThreshold : ¬ minimumAgeMet candidate)
    (transfer : ∀ x, validlyReceives x → minimumAgeMet x)
    : ¬ validlyReceives candidate := fun h => belowThreshold (transfer candidate h)

/-- ST Suppl. 39.2. A comparison with marriage (objection 2). -/
theorem lack_of_capacity_for_marriage_implies_lack_of_capacity_for_orders_only_if_the_same_required_act_is_shared
    (E : Type)
    (candidate : E)
    (mayMarry mayReceiveOrders : E → Prop)
    (unableToConsent : ¬ mayMarry candidate)
    (dignityTransfer : ∀ x, mayReceiveOrders x → mayMarry x)
    : ¬ mayReceiveOrders candidate := fun h => unableToConsent (dignityTransfer candidate h)

/-- ST Suppl. 39.2. One agent for capacity and its act (objection 3). -/
theorem lack_of_present_exercise_excludes_a_power_only_if_power_and_exercise_must_be_simultaneous
    (E : Type)
    (candidate : E)
    (currentlyExercises possessesPower : E → Prop)
    (currentIncapacity : ¬ currentlyExercises candidate)
    (simultaneity : ∀ x, possessesPower x → currentlyExercises x)
    : ¬ possessesPower candidate := fun h => currentIncapacity (simultaneity candidate h)

/-- ST Suppl. 39.2. Later permission without reiteration (contrary argument 1). -/
theorem later_ministry_without_reconferral_counts_in_favor_of_the_original_conferral_under_the_historical_rule
    (E : Type)
    (candidate : E)
    (receivesAgain laterPermitted originalOrder : E → Prop)
    (laterCase : laterPermitted candidate ∧ ¬ receivesAgain candidate)
    (ruleOfRemedy : ∀ x, laterPermitted x → ¬ originalOrder x → receivesAgain x)
    : originalOrder candidate := by
  apply Classical.byContradiction
  intro h
  exact laterCase.2 (ruleOfRemedy candidate laterCase.1 h)

/-- ST Suppl. 39.2. Comparison with baptism and confirmation (contrary argument 2). -/
theorem a_childs_reception_of_other_character_giving_sacraments_supports_orders_only_under_a_shared_eligibility_rule
    (E F : Type)
    (child : E)
    (baptism orders : F)
    (characterRite : F → Prop)
    (canReceive : E → F → Prop)
    (sharedKind : characterRite baptism ∧ characterRite orders)
    (baptismalCapacity : canReceive child baptism)
    (analogy : ∀ x r s, characterRite r → characterRite s → canReceive x r → canReceive x s)
    : canReceive child orders := analogy child baptism orders sharedKind.1 sharedKind.2 baptismalCapacity

/-- ST Suppl. 39.2. Which necessity a rule establishes (reply 1). -/
theorem a_condition_of_lawful_promotion_can_fail_even_when_the_ordination_is_valid
    (E : Type)
    (candidate : E)
    (fulfillsPrecept validlyOrdained : E → Prop)
    (caseAtHand : validlyOrdained candidate ∧ ¬ fulfillsPrecept candidate)
    : ¬ (∀ x, validlyOrdained x → fulfillsPrecept x) := fun h => caseAtHand.2 (h candidate caseAtHand.1)

/-- ST Suppl. 39.2. The recipient’s constitutive act (reply 2). -/
theorem a_sacrament_caused_by_consent_cannot_be_received_without_the_capacity_for_consent
    (E : Type)
    (candidate : E)
    (useOfReason consents marries : E → Prop)
    (incapacity : ¬ useOfReason candidate)
    (consent : ∀ x, marries x → consents x)
    (reason : ∀ x, consents x → useOfReason x)
    : ¬ marries candidate := fun h => incapacity (reason candidate (consent candidate h))

/-- ST Suppl. 39.2. A power before its use (reply 3). -/
theorem a_power_can_precede_its_exercise_even_when_the_same_person_has_power_and_exercise
    (E : Type)
    (earlier laterTime : E)
    (hasPower exercisesPower : E → Prop)
    (beforeUse : hasPower earlier ∧ ¬ exercisesPower earlier)
    (eventual : exercisesPower laterTime)
    : earlier ≠ laterTime ∧ ¬ (∀ t, hasPower t → exercisesPower t) := ⟨fun h => beforeUse.2 (h ▸ eventual), fun h => beforeUse.2 (h earlier beforeUse.1)⟩

end Aquinas.Supplement
