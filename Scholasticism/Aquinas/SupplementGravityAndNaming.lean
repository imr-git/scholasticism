import Scholasticism.Aquinas.SupplementCareAndLastingCommitment

namespace Aquinas.Supplement

/-- ST Suppl. 65.4. The objection from Judah and Tamar (objection 1). -/
theorem judahs_avoidance_of_one_wrong_does_not_order_the_two_offenses_by_moral_gravity
    (E : Type)
    (deception other : E)
    (avoids : E → Prop)
    (severity : E → Nat)
    (narrative : avoids deception ∧ ¬ avoids other)
    (objectionRank : severity other < severity deception)
    : (∃ x y, avoids x ∧ ¬ avoids y) ∧ severity other ≠ severity deception := ⟨⟨deception, other, narrative⟩, Nat.ne_of_lt objectionRank⟩

/-- ST Suppl. 65.4. Civil penalties and the adjective mortal (objection 2). -/
theorem the_absence_of_a_capital_statute_entails_absence_of_mortal_guilt_only_if_the_two_penalties_are_coextensive
    (E : Type)
    (act : E)
    (capitalUnderCivilStatute mortalInTheology : E → Prop)
    (historicalLaw : ¬ capitalUnderCivilStatute act)
    (objectorsMajor : ∀ x, mortalInTheology x → capitalUnderCivilStatute x)
    : ¬ mortalInTheology act := fun h => historicalLaw (objectorsMajor act h)

/-- ST Suppl. 65.4. Gregory on the relative weight of vices (objection 3). -/
theorem a_comparison_of_two_kinds_of_vice_cannot_order_every_individual_act_without_a_uniform_rule_for_their_members
    (E : Type)
    (spiritual carnal : E)
    (venial mortal : E → Prop)
    (particulars : venial spiritual ∧ mortal carnal)
    (incompatibility : ∀ x, venial x → ¬ mortal x)
    : mortal carnal ∧ ¬ mortal spiritual := ⟨particulars.2, incompatibility spiritual particulars.1⟩

/-- ST Suppl. 65.4. Mitigation and the object of the act (objection 4). -/
theorem a_comparison_by_strength_of_inducement_would_determine_gravity_only_if_the_object_of_the_act_supplied_no_distinct_ground
    (E : Type)
    (first second : E)
    (inducement : E → Nat)
    (mortal : E → Prop)
    (largerInducement : inducement second < inducement first)
    (secondExample : ¬ mortal second)
    (assumedRule : ∀ x y, inducement y < inducement x → mortal x → mortal y)
    : ¬ mortal first := fun h => secondExample (assumedRule first second largerInducement h)

/-- ST Suppl. 65.4. Paul’s warning about the kingdom (contrary argument 1). -/
theorem the_contrary_from_first_corinthians_requires_a_rule_linking_exclusion_from_the_kingdom_to_mortal_fault
    (E : Type)
    (caseAtIssue : E)
    (listedAsExcluded mortalFault : E → Prop)
    (paulineReading : listedAsExcluded caseAtIssue)
    (moralCriterion : ∀ x, listedAsExcluded x → mortalFault x)
    : mortalFault caseAtIssue := moralCriterion caseAtIssue paulineReading

/-- ST Suppl. 65.4. Tobit and the force of crimen (contrary argument 2). -/
theorem the_argument_from_the_word_crime_in_tobit_depends_on_a_technical_classification_of_that_term
    (E : Type)
    (conduct : E)
    (calledCrimen mortalFault : E → Prop)
    (tobitReading : calledCrimen conduct)
    (technicalSense : ∀ x, calledCrimen x → mortalFault x)
    : mortalFault conduct := technicalSense conduct tobitReading

/-- ST Suppl. 65.4. The alternatives in the first reply (reply 1). -/
theorem avoiding_one_offense_and_yielding_to_another_is_consistent_with_a_difference_in_temptation_and_does_not_rank_the_objects
    (E : Type)
    (deception other : E)
    (givesIn : E → Prop)
    (inducement : E → Nat)
    (judahsConduct : ¬ givesIn deception ∧ givesIn other)
    (circumstances : inducement deception < inducement other)
    : deception ≠ other ∧ inducement deception < inducement other := ⟨fun h => judahsConduct.1 (h ▸ judahsConduct.2), circumstances⟩

/-- ST Suppl. 65.4. Eternal and temporal penalties (reply 2). -/
theorem theft_as_classified_in_the_reply_is_a_counterexample_to_a_necessary_temporal_death_penalty_for_a_mortal_sin
    (E : Type)
    (theft : E)
    (mortalSin civilCapitalPenalty : E → Prop)
    (exampleCase : mortalSin theft ∧ ¬ civilCapitalPenalty theft)
    : ¬ (∀ x, mortalSin x → civilCapitalPenalty x) := fun h => exampleCase.2 (h theft exampleCase.1)

/-- ST Suppl. 65.4. A genus, a first movement and a deliberate act (reply 3). -/
theorem a_venial_first_movement_and_a_mortal_deliberate_act_can_belong_to_the_same_general_kind_of_vice
    (E : Type)
    (movement act : E)
    (sameBroadKind : E → E → Prop)
    (mortal : E → Prop)
    (inKind : sameBroadKind movement act)
    (differentiated : ¬ mortal movement ∧ mortal act)
    : ∃ x y, sameBroadKind x y ∧ ¬ mortal x ∧ mortal y := ⟨movement, act, inKind, differentiated⟩

/-- ST Suppl. 65.4. The circumstances closest to the species (reply 4). -/
theorem a_mitigating_difference_in_inducement_can_coexist_with_a_graver_object_under_the_authors_priority_of_matter
    (E : Type)
    (sexualAct food : E)
    (inducement harmToAssociation : E → Nat)
    (firstDifference : inducement food < inducement sexualAct)
    (secondDifference : harmToAssociation food < harmToAssociation sexualAct)
    : (inducement food < inducement sexualAct ∧ harmToAssociation food < harmToAssociation sexualAct) ∧ sexualAct ≠ food := ⟨⟨firstDifference, secondDifference⟩, fun h => Nat.ne_of_lt firstDifference (h ▸ rfl)⟩

theorem the_care_interval_failure_supplies_the_missing_parental_injury_in_the_classification_by_charity
    (endOfCommitment endOfCare : Nat) (short : endOfCommitment < endOfCare)
    (injuresRequiredCare contraryToCharity : Prop)
    (carePrinciple : (¬ (∀ t, t < endOfCare → t < endOfCommitment)) → injuresRequiredCare)
    (moralPrinciple : injuresRequiredCare → contraryToCharity) : contraryToCharity :=
  moralPrinciple (carePrinciple
    (a_shorter_commitment_cannot_cover_all_the_times_when_nurture_and_instruction_are_required
      endOfCommitment endOfCare short))

/-- ST Suppl. 65.5. Two rules classed as natural (objection 1). -/
theorem dispensing_a_derived_precept_does_not_entail_a_power_to_dispense_every_precept_classified_as_natural
    (E : Type)
    (first second : E)
    (naturalRule dispensable : E → Prop)
    (bothNatural : naturalRule first ∧ naturalRule second)
    (difference : dispensable first ∧ ¬ dispensable second)
    : (naturalRule first ∧ naturalRule second) ∧ first ≠ second := ⟨bothNatural, fun h => difference.2 (h ▸ difference.1)⟩

/-- ST Suppl. 65.5. The objection from patriarchal households (objection 2). -/
theorem the_case_of_enslavement_excludes_marital_standing_only_if_the_two_statuses_are_assumed_incompatible_in_every_respect
    (E : Type)
    (person : E)
    (enslaved standsAsWife : E → Prop)
    (status : enslaved person)
    (allegedExclusion : ∀ x, enslaved x → ¬ standsAsWife x)
    : ¬ standsAsWife person := allegedExclusion person status

/-- ST Suppl. 65.5. Hagar and Ishmael (objection 3). -/
theorem the_exclusion_of_ishmael_from_inheritance_would_decide_hagars_status_only_if_every_child_of_a_wife_were_an_heir
    (E : Type)
    (hagar ishmael : E)
    (wife childHeir : E → Prop)
    (narrativeExclusion : ¬ childHeir ishmael)
    (claimedTest : wife hagar → childHeir ishmael)
    : ¬ wife hagar := fun h => narrativeExclusion (claimedTest h)

/-- ST Suppl. 65.5. The commandment against adultery (contrary argument 1). -/
theorem the_decalogue_argument_needs_the_inclusion_of_the_particular_case_under_the_prohibition
    (E : Type)
    (arrangement : E)
    (fallsUnderCommand everPermitted : E → Prop)
    (classification : fallsUnderCommand arrangement)
    (permanence : ∀ x, fallsUnderCommand x → ¬ everPermitted x)
    : ¬ everPermitted arrangement := permanence arrangement classification

/-- ST Suppl. 65.5. The rule of parity attributed to Ambrose (contrary argument 2). -/
theorem the_parity_argument_attributed_to_ambrose_transmits_the_stated_restriction_in_the_comparable_case
    (E : Type)
    (husband wife : E)
    (permittedInThisRespect : E → Prop)
    (restrictionOnWife : ¬ permittedInThisRespect wife)
    (parity : permittedInThisRespect husband → permittedInThisRespect wife)
    : ¬ permittedInThisRespect husband := fun h => restrictionOnWife (parity h)

/-- ST Suppl. 65.5. The threshold inherited from the earlier articles (reply 1). -/
theorem the_derived_precept_concession_cannot_extend_to_a_case_classified_under_primary_precepts
    (E : Type)
    (pluralMarriage unmarriedUnion : E)
    (withinDispensableClass : E → Prop)
    (firstClassification : withinDispensableClass pluralMarriage)
    (secondClassification : ¬ withinDispensableClass unmarriedUnion)
    : pluralMarriage ≠ unmarriedUnion := fun h => secondClassification (h ▸ firstClassification)

/-- ST Suppl. 65.5. The senses of the word wife (reply 2). -/
theorem standing_as_a_wife_relative_to_a_lasting_household_bond_can_coexist_with_the_lack_of_equal_social_standing_in_the_authors_account
    (E : Type)
    (woman : E)
    (durableBond equalHouseholdStanding : E → Prop)
    (historicalDescription : durableBond woman ∧ ¬ equalHouseholdStanding woman)
    : ¬ (∀ p, durableBond p → equalHouseholdStanding p) := fun h => historicalDescription.2 (h woman historicalDescription.1)

/-- ST Suppl. 65.5. Hagar, Esau and Jacob’s children (reply 3). -/
theorem the_two_scriptural_counterexamples_show_that_neither_free_birth_nor_servile_birth_determines_inheritance_in_these_narratives
    (E : Type)
    (esau jacobsChild : E)
    (bornOfFreeWoman bornOfEnslavedWoman heir : E → Prop)
    (esauCase : bornOfFreeWoman esau ∧ ¬ heir esau)
    (jacobCase : bornOfEnslavedWoman jacobsChild ∧ heir jacobsChild)
    : ¬ (∀ x, bornOfFreeWoman x → heir x) ∧ ¬ (∀ x, bornOfEnslavedWoman x → ¬ heir x) := ⟨fun h => esauCase.2 (h esau esauCase.1), fun h => h jacobsChild jacobCase.1 jacobCase.2⟩

theorem narrative_occurrence_and_an_exception_to_a_derived_rule_do_not_supply_dispensation_from_a_primary_rule
    (need grant : Bool) (E : Type) (unapproved : E) (recorded approved : E → Prop)
    (narrative : recorded unapproved) (moralJudgment : ¬ approved unapproved) :
    (¬ ∀ e, recorded e → approved e) ∧
      permittedAsExceptionalDispensation .primaryPrecept need grant = false :=
  ⟨fun h => moralJudgment (h unapproved narrative), rfl⟩

end Aquinas.Supplement
