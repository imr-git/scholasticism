import Scholasticism.Aquinas.CausalResponsibilityAndTheTimeOfRestitutionDisputed
import Scholasticism.Aquinas.JusticeAndPartiality

namespace Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed

/-- II-II.63.1, arg. 1. The first objection moves from the dignity included in the name person to the relevant dignity used in just distributions. -/
theorem identifying_every_consideration_of_a_person_with_a_relevant_qualification_would_remove_the_distinction_from_partiality
    {G : Type}
    (personal qualification admissible : G → Prop)
    (ground : G)
    (personalFeature : personal ground)
    (proposedIdentity : ∀ g, personal g → qualification g)
    (distribution : ∀ g, qualification g → admissible g) :
    admissible ground := distribution ground (proposedIdentity ground personalFeature)

/-- II-II.63.1, arg. 2. The objector compares the value of persons and goods, treating that general comparison as sufficient to justify a particular ground. -/
theorem the_precedence_of_persons_over_things_supports_the_objection_only_if_general_excellence_decides_relevance_to_a_given_distribution
    {G : Type}
    (superiorInGeneral aptForThisCase : G → Prop)
    (personalGround : G)
    (dignity : superiorInGeneral personalGround)
    (proposedTransfer : ∀ g, superiorInGeneral g → aptForThisCase g) :
    aptForThisCase personalGround := proposedTransfer personalGround dignity

/-- II-II.63.1, arg. 3. The objection reads the contrast in Matthew 24 as a case of unequal awards to equal claimants. The proof isolates the extra premise connecting a gratuitous gift to an owed share. -/
theorem the_appeal_to_different_gifts_of_grace_requires_grace_to_fall_under_a_rule_for_owed_shares
    {G : Type}
    (gratuitous governedByShareRule : G → Prop)
    (grace : G)
    (gift : gratuitous grace)
    (analogy : ∀ g, gratuitous g → governedByShareRule g) :
    governedByShareRule grace := analogy grace gift

/-- II-II.63.1, s. c.. The contrary cites Deuteronomy 1 on not accepting the person in judgment and applies its moral premise about what divine law prohibits. -/
theorem deuteronomys_prohibition_of_personal_favor_places_it_under_the_contrarys_rule_for_a_divine_prohibition
    {A : Type}
    (favorsPerson prohibited sinful : A → Prop)
    (decision : A)
    (instanceGiven : favorsPerson decision)
    (deuteronomy : ∀ a, favorsPerson a → prohibited a)
    (normativeRule : ∀ a, prohibited a → sinful a) :
    sinful decision := normativeRule decision (deuteronomy decision instanceGiven)

inductive AllocationContext where
  | familyInheritance | teachingOffice

inductive CandidateAttribute where
  | kinship | learning

def relevantQualification : AllocationContext → CandidateAttribute → Prop
  | .familyInheritance, .kinship => True
  | .teachingOffice, .learning => True
  | _, _ => False

/-- II-II.63.1, ad 1. Relevance belongs to a feature in relation to a particular due. -/
theorem kinship_can_be_relevant_to_a_family_inheritance_and_irrelevant_to_a_teaching_appointment :
    relevantQualification .familyInheritance .kinship ∧
    ¬ relevantQualification .teachingOffice .kinship ∧
    relevantQualification .teachingOffice .learning := ⟨True.intro, id, True.intro⟩

/-- II-II.63.1, ad 2. The reply distinguishes excellence in itself from being due this specific good. The subsequent article-level comparison supplies two differing rankings. -/
theorem a_persons_general_dignity_does_not_determine_fitness_for_every_particular_office
    {P : Type}
    (betterInGeneral fitterForOffice : P → P → Prop)
    (first second : P)
    (general : betterInGeneral first second)
    (office : fitterForOffice second first)
    (asymmetry : ∀ p q, fitterForOffice p q → ¬ fitterForOffice q p) :
    ¬ (∀ p q, betterInGeneral p q → fitterForOffice p q) := Aquinas.JusticeAndPartiality.fitness_for_a_spiritual_office_can_differ_from_a_comparison_of_personal_excellence betterInGeneral fitterForOffice first second general office asymmetry

/-- II-II.63.1, ad 3. Aquinas treats grace as gratuitous and reads Matthew 20 through the giver’s liberty over what is his. The objection’s rule for owed shares requires a claim the gratuitous recipient lacks. -/
theorem a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim
    {G : Type}
    (gratuitous alreadyOwed settlesDebt : G → Prop)
    (grace : G)
    (gift : gratuitous grace)
    (freedom : ∀ g, gratuitous g → ¬ alreadyOwed g)
    (justice : ∀ g, settlesDebt g → alreadyOwed g) :
    gratuitous grace ∧ ¬ settlesDebt grace := ⟨gift, fun h => freedom grace gift (justice grace h)⟩

/-- II-II.63.2, arg. 1. The objection adduces ecclesial custom and already acknowledges that kinship need not establish fitness for the benefice. -/
theorem customary_appointment_of_relatives_would_justify_the_practice_only_if_custom_itself_established_its_justice
    {A : Type}
    (customary just : A → Prop)
    (appointment : A)
    (custom : customary appointment)
    (proposedNorm : ∀ a, customary a → just a) :
    just appointment := proposedNorm appointment custom

/-- II-II.63.2, arg. 2. The objection invokes James 2 and a medieval practice concerning marriage dispensations. It supposes that rank itself supplies the ground. -/
theorem a_difference_in_dispensations_for_persons_of_rank_would_be_partial_if_rank_were_the_sole_irrelevant_ground
    {A : Type}
    (basedOnRank irrelevantGround showsPartiality : A → Prop)
    (dispensation : A)
    (practice : basedOnRank dispensation)
    (interpretation : ∀ a, basedOnRank a → irrelevantGround a)
    (partiality : ∀ a, irrelevantGround a → showsPartiality a) :
    showsPartiality dispensation := partiality dispensation (interpretation dispensation practice)

/-- II-II.63.2, arg. 3. The objector adduces the lawfulness of electing someone good and infers full moral justification in the election. -/
theorem the_objection_to_requiring_the_best_candidate_reads_judicial_validity_as_exhausting_the_electors_moral_responsibility
    {A : Type}
    (legallyValid morallyJustified : A → Prop)
    (election : A)
    (validity : legallyValid election)
    (proposedIdentity : ∀ a, legallyValid a → morallyJustified a) :
    morallyJustified election := proposedIdentity election validity

/-- II-II.63.2, arg. 4. The objection contrasts choosing from the church’s own membership with a possible difference in suitability favoring an external candidate. -/
theorem a_rule_favoring_an_internal_candidate_might_exclude_a_more_qualified_outsider_under_the_objectors_comparison
    {P : Type}
    (member chosen : P → Prop)
    (outsider : P)
    (outside : ¬ member outsider)
    (restriction : ∀ p, chosen p → member p) :
    ¬ chosen outsider := fun h => outside (restriction outsider h)

/-- II-II.63.2, s. c.. The contrary cites the Augustinian gloss on James 2, referring to the poorer candidate who is better instructed and holier. -/
theorem the_gloss_on_james_condemns_an_ecclesial_preference_for_wealth_that_displaces_the_more_suitable_candidate
    {A : Type}
    (prefersForWealth displacesQualified showsPartiality : A → Prop)
    (choice : A)
    (caseGiven : prefersForWealth choice ∧ displacesQualified choice)
    (gloss : ∀ a, prefersForWealth a → displacesQualified a → showsPartiality a) :
    showsPartiality choice := gloss choice caseGiven.1 caseGiven.2

/-- II-II.63.2, ad 1. Aquinas reads First Corinthians 4 as making a prelate a steward. He separately considers equal fitness, grounds for confidence and scandal. The selected case concerns the relative inferior on both relevant measures. -/
theorem a_stewards_duty_to_allocate_for_the_common_good_excludes_a_family_preference_for_a_less_suitable_candidate
    {A : Type}
    (kinPreference losesRelevantFitness allowedForSteward : A → Prop)
    (appointment : A)
    (defect : kinPreference appointment ∧ losesRelevantFitness appointment)
    (office : ∀ a, allowedForSteward a → ¬ losesRelevantFitness a) :
    kinPreference appointment ∧ ¬ allowedForSteward appointment := ⟨defect.1, fun h => office appointment h defect.2⟩

/-- II-II.63.2, ad 2. Aquinas justifies the medieval practice by a proposed common benefit of a peace agreement. The model distinguishes that claimed relational ground from mere rank and leaves its historical truth an assumption. -/
theorem the_historical_defense_of_a_dispensation_invokes_the_public_good_of_peace_as_a_ground_distinct_from_wealth_itself
    {A : Type}
    (allegedPeaceBenefit relevantToCommunity wealthAlone : A → Prop)
    (dispensation : A)
    (historicalGround : allegedPeaceBenefit dispensation)
    (distinction : ¬ wealthAlone dispensation)
    (relevance : ∀ a, allegedPeaceBenefit a → relevantToCommunity a) :
    relevantToCommunity dispensation ∧ ¬ wealthAlone dispensation := ⟨relevance dispensation historicalGround, distinction⟩

/-- II-II.63.2, ad 3. Scores model one stipulated office-relevant comparison, leaving the basis for the scores open. -/
theorem a_qualified_election_can_meet_a_minimum_public_standard_while_failing_the_comparative_duty_of_conscience :
    ∃ chosen alternative threshold : Nat,
      threshold ≤ chosen ∧ threshold ≤ alternative ∧ ¬ alternative ≤ chosen := by
  exact ⟨2, 3, 1, by decide, by decide, by decide⟩

/-- II-II.63.2, ad 4. Aquinas argues from a usual connection between long attachment and service, citing Deuteronomy 17 by analogy. The model makes that connection conditional rather than exceptionless. -/
theorem familiarity_with_a_local_church_can_count_when_it_bears_on_service_to_that_community
    {P : Type}
    (localAttachment supportsService relevantQualification : P → Prop)
    (candidate : P)
    (attachment : localAttachment candidate)
    (inThisCase : localAttachment candidate → supportsService candidate)
    (criterion : ∀ p, supportsService p → relevantQualification p) :
    relevantQualification candidate := criterion candidate (inThisCase attachment)

end Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed
