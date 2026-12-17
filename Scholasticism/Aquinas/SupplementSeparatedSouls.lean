import Scholasticism.Aquinas.SupplementMarriageLaw

namespace Aquinas.Supplement

/-- ST Suppl. 69.1. Place assigned by fittingness. -/
theorem a_place_assigned_by_fittingness_does_not_entail_corporeal_dependence
    (E F : Type)
    (soul : E)
    (heaven : F)
    (participates : E → Prop)
    (assignedTo dependsOn : E → F → Prop)
    (participation : participates soul)
    (congruity : ∀ x, participates x → assignedTo x heaven)
    (spiritual : ¬ dependsOn soul heaven)
    : assignedTo soul heaven ∧ ¬ dependsOn soul heaven := ⟨congruity soul participation, spiritual⟩

/-- ST Suppl. 69.2. Merit, end and an intervening obstacle. -/
theorem an_outstanding_impediment_qualifies_immediate_reception
    (E : Type)
    (soul : E)
    (deservesGlory owesPurification immediatelyReceives eventuallyReceives : E → Prop)
    (merit : deservesGlory soul)
    (debt : owesPurification soul)
    (endRule : ∀ x, deservesGlory x → eventuallyReceives x)
    (obstacle : ∀ x, owesPurification x → ¬ immediatelyReceives x)
    : eventuallyReceives soul ∧ ¬ immediatelyReceives soul := ⟨endRule soul merit, obstacle soul debt⟩

/-- ST Suppl. 69.3. Temporary manifestation and final status. -/
theorem a_temporary_appearance_need_not_change_a_final_assignment
    (E : Type)
    (soul : E)
    (temporarilyAppears finalAssignmentRevoked : E → Prop)
    (appearance : temporarilyAppears soul)
    (stable : ¬ finalAssignmentRevoked soul)
    : ¬ (∀ x, temporarilyAppears x → finalAssignmentRevoked x) := fun h => stable (h soul appearance)

/-- ST Suppl. 69.4. Abraham’s bosom and the limbo of the fathers. -/
theorem two_descriptions_once_coinstantiated_can_subsequently_diverge
    (E : Type)
    (before after : E)
    (restOfFaith delayedVision : E → Prop)
    (earlyRest : restOfFaith before)
    (earlierDelay : delayedVision before)
    (laterRest : restOfFaith after)
    (fulfillment : ¬ delayedVision after)
    : (∃ x, restOfFaith x ∧ delayedVision x) ∧ ¬ (∀ x, restOfFaith x → delayedVision x) := ⟨⟨before, earlyRest, earlierDelay⟩, fun h => fulfillment (h after laterRest)⟩

/-- ST Suppl. 69.5. Location and quality of condition. -/
theorem the_distinction_of_conditions_does_not_depend_on_placing_them_in_different_regions
    (E F : Type)
    (fathers damned : E)
    (region : E → F)
    (tormented : E → Prop)
    (location : region fathers = region damned)
    (first : ¬ tormented fathers)
    (second : tormented damned)
    : region fathers = region damned ∧ fathers ≠ damned := ⟨location, fun h => first (h ▸ second)⟩

/-- ST Suppl. 69.6. The role of hope in a disputed medieval account. -/
theorem the_presence_of_hope_distinguishes_two_subjects_of_deprivation
    (E : Type)
    (father child : E)
    (hopesForVision : E → Prop)
    (hope : hopesForVision father)
    (deniedInSource : ¬ hopesForVision child)
    : father ≠ child := fun h => deniedInSource (h ▸ hope)

/-- ST Suppl. 69.7. Classifying the states of departed souls. -/
theorem different_grounds_for_delay_distinguish_temporary_conditions
    (E : Type)
    (penitent father : E)
    (awaitsVision personalDebt commonHistoricalObstacle : E → Prop)
    (first : awaitsVision penitent ∧ personalDebt penitent)
    (second : awaitsVision father ∧ commonHistoricalObstacle father)
    (distinction : ¬ personalDebt father)
    : (∃ x, awaitsVision x ∧ personalDebt x) ∧ (∃ x, awaitsVision x ∧ ¬ personalDebt x ∧ commonHistoricalObstacle x) := ⟨⟨penitent, first⟩, ⟨father, second.1, distinction, second.2⟩⟩

/-- ST Suppl. 70.1. The root of organic powers. -/
theorem remaining_as_a_root_differs_from_remaining_as_an_exercisable_power
    (E : Type)
    (soul : E)
    (separated retainsSource presentlyHasOrganicPower : E → Prop)
    (apart : separated soul)
    (rootRule : ∀ x, separated x → retainsSource x)
    (organRule : ∀ x, separated x → ¬ presentlyHasOrganicPower x)
    : retainsSource soul ∧ ¬ presentlyHasOrganicPower soul := ⟨rootRule soul apart, organRule soul apart⟩

/-- ST Suppl. 70.2. The subject of sensory operations. -/
theorem the_need_for_a_living_organ_excludes_present_sensation_in_separation
    (E : Type)
    (soul : E)
    (actualSensation hasOrgan : E → Prop)
    (separation : ¬ hasOrgan soul)
    (subject : ∀ x, actualSensation x → hasOrgan x)
    : ¬ actualSensation soul := fun h => separation (subject soul h)

/-- ST Suppl. 70.3. Corporeal fire and an incorporeal sufferer. -/
theorem an_instrument_can_afflict_a_spirit_through_an_imposed_restraint
    (E : Type)
    (soul : E)
    (detained perceivedAsHarm afflicted : E → Prop)
    (constraint : detained soul)
    (apprehension : ∀ x, detained x → perceivedAsHarm x)
    (suffering : ∀ x, perceivedAsHarm x → afflicted x)
    : afflicted soul := suffering soul (apprehension soul constraint)

/-- ST Suppl. 71.1. What one person’s acts can do for another. -/
theorem satisfaction_can_be_assigned_without_transferring_the_other_persons_state
    (E : Type)
    (benefactor recipient : E)
    (assigns : E → E → Prop)
    (helpedInDebt advancesInPersonalMerit : E → Prop)
    (offering : assigns benefactor recipient)
    (communication : ∀ x y, assigns x y → helpedInDebt y)
    (personal : ¬ advancesInPersonalMerit recipient)
    : helpedInDebt recipient ∧ ¬ advancesInPersonalMerit recipient := ⟨communication benefactor recipient offering, personal⟩

/-- ST Suppl. 71.2. Suffrages across death. -/
theorem charity_across_death_can_support_relief_without_a_change_of_final_state
    (E : Type)
    (deceased : E)
    (unitedInCharity reliefPossible stateChanges : E → Prop)
    (union : unitedInCharity deceased)
    (sharing : ∀ x, unitedInCharity x → reliefPossible x)
    (stability : ¬ stateChanges deceased)
    : reliefPossible deceased ∧ ¬ stateChanges deceased := ⟨sharing deceased union, stability⟩

/-- ST Suppl. 71.3. The work and the worker. -/
theorem the_sacramental_work_and_the_ministers_own_merit_can_diverge
    (E : Type)
    (rite : E)
    (validOffering fruit personalMerit : E → Prop)
    (sacrament : validOffering rite)
    (efficacy : ∀ x, validOffering x → fruit x)
    (defect : ¬ personalMerit rite)
    : fruit rite ∧ ¬ personalMerit rite := ⟨efficacy rite sacrament, defect⟩

/-- ST Suppl. 71.4. Satisfaction and merit for the benefactor. -/
theorem satisfaction_for_one_debt_and_merit_for_the_agent_have_different_subjects
    (E : Type)
    (giver recipient : E)
    (satisfied meritorious : E → Prop)
    (assignment : satisfied recipient)
    (distinctDebt : ¬ satisfied giver)
    (charity : meritorious giver)
    : satisfied recipient ∧ meritorious giver ∧ ¬ satisfied giver := ⟨assignment, charity, distinctDebt⟩

/-- ST Suppl. 71.5. The exclusion of the damned. -/
theorem a_fixed_final_penalty_excludes_the_ordinary_effect_of_suffrage
    (E : Type)
    (soul : E)
    (finalPenalty remissible helpedByOrdinarySuffrage : E → Prop)
    (endState : finalPenalty soul)
    (finality : ∀ x, finalPenalty x → ¬ remissible x)
    (effect : ∀ x, helpedByOrdinarySuffrage x → remissible x)
    : ¬ helpedByOrdinarySuffrage soul := fun h => finality soul endState (effect soul h)

/-- ST Suppl. 71.6. Suffrages for those undergoing purification. -/
theorem an_outstanding_satisfactory_debt_can_be_addressed_by_anothers_offering
    (E : Type)
    (giver soul : E)
    (offersFor : E → E → Prop)
    (purgatorialDebt relief : E → Prop)
    (suffrage : offersFor giver soul)
    (debt : purgatorialDebt soul)
    (substitution : ∀ x y, offersFor x y → purgatorialDebt y → relief y)
    : relief soul := substitution giver soul suffrage debt

/-- ST Suppl. 71.7. The compiler’s conclusion about unbaptized children. -/
theorem a_suffrage_that_does_not_change_status_cannot_supply_the_missing_status
    (E : Type)
    (child : E)
    (requiresChange helped : E → Prop)
    (condition : requiresChange child)
    (limit : ∀ x, requiresChange x → ¬ helped x)
    : ¬ helped child := limit child condition

/-- ST Suppl. 71.8. Suffrages and the blessed. -/
theorem assistance_in_a_respect_requires_need_in_that_respect
    (E F : Type)
    (saint : E)
    (helpedIn needyIn : E → F → Prop)
    (fullness : ∀ r, ¬ needyIn saint r)
    (aid : ∀ x r, helpedIn x r → needyIn x r)
    : ¬ (∃ r, helpedIn saint r) := by
  rintro ⟨r, h⟩
  exact fullness r (aid saint r h)

/-- ST Suppl. 71.9. The Eucharist, alms and prayer. -/
theorem communion_and_directed_intention_explain_the_principal_suffrages
    (E : Type)
    (eucharist alms prayer : E)
    (expressesCharity directedToOther recommended : E → Prop)
    (sacrament : expressesCharity eucharist)
    (gift : expressesCharity alms)
    (petition : directedToOther prayer)
    (grounds : ∀ x, expressesCharity x ∨ directedToOther x → recommended x)
    : recommended eucharist ∧ recommended alms ∧ recommended prayer := ⟨grounds eucharist (Or.inl sacrament), grounds alms (Or.inl gift), grounds prayer (Or.inr petition)⟩

/-- ST Suppl. 71.10. Indulgences and an appropriate cause. -/
theorem suffrage_for_the_dead_does_not_confer_unrestricted_jurisdiction
    (E : Type)
    (grant : E)
    (suitableCause efficacious : E → Prop)
    (noCause : ¬ suitableCause grant)
    (requirement : ∀ x, efficacious x → suitableCause x)
    : ¬ efficacious grant := fun h => noCause (requirement grant h)

/-- ST Suppl. 71.11. The indirect effects of burial. -/
theorem burial_can_help_indirectly_through_the_prayers_it_evokes
    (E : Type)
    (funeral : E)
    (movesCompassion promptsPrayer indirectBenefit : E → Prop)
    (ceremony : movesCompassion funeral)
    (response : ∀ x, movesCompassion x → promptsPrayer x)
    (benefit : ∀ x, promptsPrayer x → indirectBenefit x)
    : indirectBenefit funeral := benefit funeral (response funeral ceremony)

/-- ST Suppl. 71.12. Shared charity and directed satisfaction. -/
theorem a_designated_satisfaction_has_a_specific_beneficiary
    (E : Type)
    (recipient other : E)
    (creditedWithOffering : E → Prop)
    (designated : creditedWithOffering recipient)
    (specific : ∀ x, creditedWithOffering x → x = recipient)
    (distinctPerson : other ≠ recipient)
    : creditedWithOffering recipient ∧ ¬ creditedWithOffering other := ⟨designated, fun h => distinctPerson (specific other h)⟩

/-- ST Suppl. 71.13. One person or several recipients. -/
theorem sharing_a_fixed_satisfactory_value_can_reduce_an_individual_share
    (individual shared : Nat)
    (positiveShare : 0 < shared)
    (division : individual = shared + shared)
    : shared < individual := by
  rw [division]
  exact Nat.lt_add_of_pos_right positiveShare

/-- ST Suppl. 71.14. Time of release and completeness of release. -/
theorem earlier_completion_and_equal_final_remission_are_compatible
    (E : Type)
    (first second : E)
    (completionAt : E → Nat)
    (finallyFree : E → Prop)
    (timing : completionAt first < completionAt second)
    (endState : ∀ x, finallyFree x)
    : completionAt first < completionAt second ∧ finallyFree first ∧ finallyFree second := ⟨timing, endState first, endState second⟩

/-- ST Suppl. 72.1. Knowing petitions in the Word. -/
theorem knowledge_of_petitions_follows_from_the_assigned_ministry_of_intercession
    (E F : Type)
    (saint : E)
    (petition : F)
    (necessaryForOffice knownInWord : E → F → Prop)
    (intercession : necessaryForOffice saint petition)
    (revelation : ∀ x y, necessaryForOffice x y → knownInWord x y)
    : knownInWord saint petition := revelation saint petition intercession

/-- ST Suppl. 72.2. Intercession as a mediated return. -/
theorem mediated_return_to_god_can_pass_through_the_requested_intercessor
    (E : Type)
    (petitioner saint god : E)
    (asks intercedesWith : E → E → Prop)
    (appeal : asks petitioner saint)
    (mediation : intercedesWith saint god)
    : ∃ intermediary, asks petitioner intermediary ∧ intercedesWith intermediary god := ⟨saint, appeal, mediation⟩

/-- ST Suppl. 72.3. The efficacy of the saints’ prayers. -/
theorem an_antecedent_desire_need_not_be_a_petition_willed_absolutely
    (E : Type)
    (petition : E)
    (desiredAntecedently absolutelyWilled fulfilled : E → Prop)
    (desire : desiredAntecedently petition)
    (outcome : ¬ fulfilled petition)
    (conformity : ∀ x, absolutelyWilled x → fulfilled x)
    : desiredAntecedently petition ∧ ¬ absolutelyWilled petition := ⟨desire, fun h => outcome (conformity petition h)⟩

end Aquinas.Supplement
