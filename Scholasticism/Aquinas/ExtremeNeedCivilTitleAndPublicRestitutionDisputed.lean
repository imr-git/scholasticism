import Scholasticism.Aquinas.BiblicalJudgmentRestitutionAndGravityOfTheftDisputed

namespace Aquinas.ExtremeNeedCivilTitleAndPublicRestitutionDisputed

/-- II-II.66.7, arg. 1. The objection cites the decretal’s three weeks of penance for a specified case of hunger or lack of clothing. The penitential premise yields fault for that case. -/
theorem the_decretal_objection_infers_fault_from_an_imposed_penance_in_the_case_the_decretal_describes
    {C : Type}
    (assignedPenance fault : C → Prop)
    (caseInText : C)
    (decretal : assignedPenance caseInText)
    (criterion : ∀ c, assignedPenance c → fault c) :
    fault caseInText := criterion caseInText decretal

/-- II-II.66.7, arg. 2. The objector cites Aristotle’s Ethics II. The argument starts with correct classification as theft and leaves open whether the exceptional case meets that classification. -/
theorem a_good_end_cannot_justify_an_act_that_remains_within_an_intrinsically_wrong_species
    {A : Type}
    (theft intrinsicallyWrong legitimate reliefIntended : A → Prop)
    (act : A)
    (classification : theft act)
    (purpose : reliefIntended act)
    (aristotle : ∀ a, theft a → intrinsicallyWrong a)
    (limit : ∀ a, intrinsicallyWrong a → ¬ legitimate a) :
    reliefIntended act ∧ ¬ legitimate act := ⟨purpose, limit act (aristotle act classification)⟩

/-- II-II.66.7, arg. 3. The objection cites Augustine against wrongful acquisition for almsgiving, then invokes like love of self and neighbor to transfer that prohibition to self-relief. -/
theorem the_objection_from_almsgiving_depends_on_transferring_a_prohibition_between_two_beneficiaries
    {P : Type}
    (forbiddenMeans : P → Prop)
    (self neighbor : P)
    (augustine : forbiddenMeans neighbor)
    (symmetry : forbiddenMeans neighbor ↔ forbiddenMeans self) :
    forbiddenMeans self := symmetry.mp augustine

/-- II-II.66.7, s. c.. The contrary appeals to common use in necessity. The relevant change affects the reach of a claim to exclusive use of the needed good. -/
theorem a_good_available_in_common_for_urgent_relief_cannot_be_withheld_under_an_unqualified_exclusive_right
    {G : Type}
    (commonForNecessity mayExcludeEveryone : G → Prop)
    (provision : G)
    (urgentDestination : commonForNecessity provision)
    (commonUse : ∀ g, commonForNecessity g → ¬ mayExcludeEveryone g) :
    ¬ mayExcludeEveryone provision := commonUse provision urgentDestination

/-- II-II.66.7, ad 1. Aquinas limits the decretal to a need that is not urgent. Its stated scope cannot include the case now under discussion. -/
theorem a_decretal_applying_to_nonurgent_cases_does_not_settle_the_extreme_case_by_subsumption
    {C : Type}
    (urgent withinDecretal : C → Prop)
    (emergency : C)
    (presentDanger : urgent emergency)
    (jurisdiction : ∀ c, withinDecretal c → ¬ urgent c) :
    ¬ withinDecretal emergency := fun h => jurisdiction emergency h presentDanger

/-- II-II.66.7, ad 2. The reply appeals to the natural destination of goods when extreme need makes sustenance due to the person. An item due to that person lacks the relevant alienness in the definition of theft. -/
theorem the_prior_due_of_sustenance_changes_the_alienness_condition_in_the_moral_description
    {A : Type}
    (sustenanceDue alienInUse theft : A → Prop)
    (relief : A)
    (necessity : sustenanceDue relief)
    (limitOfTitle : ∀ a, sustenanceDue a → ¬ alienInUse a)
    (definitionOfTheft : ∀ a, theft a → alienInUse a) :
    ¬ theft relief := fun h => limitOfTitle relief necessity (definitionOfTheft relief h)

/-- II-II.66.7, ad 3. The reply invokes equivalent necessity in a neighbor. The norm concerns the endangered person, so the recipient need not also be the person offering help. -/
theorem the_claim_of_extreme_need_applies_to_a_neighbor_as_well_as_to_the_person_giving_aid
    {P : Type}
    (endangered hasClaim : P → Prop)
    (helper neighbor : P)
    (distinctPeople : helper ≠ neighbor)
    (danger : endangered neighbor)
    (naturalDestination : ∀ p, endangered p → hasClaim p) :
    ∃ p, p ≠ helper ∧ hasClaim p := ⟨neighbor, Ne.symm distinctPeople, naturalDestination neighbor danger⟩

/-- II-II.66.8, arg. 1. Ambrose speaks of reserving goods for distribution in the historical setting cited by the objector. The distinction between custody and title prevents an inference to private ownership. -/
theorem ambroses_rule_about_goods_held_for_distribution_does_not_give_the_holder_a_private_title
    {G : Type}
    (heldForDistribution personallyOwned : G → Prop)
    (goods : G)
    (ambrose : heldForDistribution goods)
    (reserved : ¬ personallyOwned goods) :
    ¬ (∀ g, heldForDistribution g → personallyOwned g) := fun h => reserved (h goods ambrose)

/-- II-II.66.8, arg. 2. The objection cites Augustine writing to Vincentius about Donatists. The cited legal judgment supplies a premise specific to the addressed group and occasion. -/
theorem the_augustinian_citation_refers_to_an_earthly_judgment_in_the_case_it_names
    {C : Type}
    (addressedInLetter subjectToJudgment universalReligiousRule : C → Prop)
    (historicalCase : C)
    (addressee : addressedInLetter historicalCase)
    (ruling : subjectToJudgment historicalCase)
    (caution : ¬ universalReligiousRule historicalCase) :
    ∃ c, addressedInLetter c ∧ subjectToJudgment c ∧ ¬ universalReligiousRule c := ⟨historicalCase, addressee, ruling, caution⟩

/-- II-II.66.8, arg. 3. The objection reasons from prevalence and the unwelcome conclusion about many princes. An instance of a prevalent but unjust exaction refutes the proposed general warrant. -/
theorem a_widespread_princely_practice_needs_a_further_premise_before_frequency_can_establish_justice
    {A : Type}
    (widespread just : A → Prop)
    (exaction : A)
    (practice : widespread exaction)
    (injury : ¬ just exaction) :
    ¬ (∀ a, widespread a → just a) := fun h => injury (h exaction practice)

/-- II-II.66.8, s. c.. Aquinas cites Isaiah 61. Under the contrary’s premise that lawfully acquired goods may be offered, exclusion from a just offering rules out lawful acquisition in the case considered. -/
theorem isaiahs_rejection_of_an_offering_supplies_the_contrarys_argument_against_its_lawful_origin
    {G : Type}
    (lawfullyAcquired possibleOffering : G → Prop)
    (extortedGood : G)
    (isaiah : ¬ possibleOffering extortedGood)
    (offering : ∀ g, lawfullyAcquired g → possibleOffering g) :
    ¬ lawfullyAcquired extortedGood := fun h => isaiah (offering extortedGood h)

/-- II-II.66.8, ad 1. The reply cites Augustine on acquisitiveness. The earlier article on public peace proves that authority and a just cause cannot supply a missing right intention. -/
theorem the_moral_assessment_of_a_public_cause_still_depends_on_the_actors_intention
    {A : Type}
    (publicAuthority justCause rightIntention meetsConditions : A → Prop)
    (caseUnderReview : A)
    (authority : publicAuthority caseUnderReview)
    (cause : justCause caseUnderReview)
    (greed : ¬ rightIntention caseUnderReview)
    (moralCondition : ∀ a, meetsConditions a → rightIntention a) :
    publicAuthority caseUnderReview ∧ justCause caseUnderReview ∧ ¬ meetsConditions caseUnderReview := Aquinas.CharityAndPublicPeace.authority_and_cause_do_not_compensate_for_a_wrong_intention publicAuthority justCause rightIntention meetsConditions caseUnderReview authority cause greed moralCondition

/-- II-II.66.8, ad 2. Aquinas confines the Augustinian text to a supposed public-law judgment. His earlier account of civil titles provides the contrasting case of a human ground that persists across religious difference. -/
theorem a_cited_historical_judgment_does_not_make_religious_difference_itself_a_private_title
    {T : Type}
    (humanGroundAfter validAfter : T → Prop)
    (title : T)
    (standing : humanGroundAfter title)
    (civilGround : ∀ t, humanGroundAfter t → validAfter t) :
    ∃ t, validAfter t ∧ humanGroundAfter t := Aquinas.FaithUnbelief.an_existing_title_can_survive_a_change_of_confession humanGroundAfter validAfter title standing civilGround

/-- II-II.66.8, ad 3. Aquinas compares the unjust prince with a robber, citing Augustine and Ezekiel 22. Restitution follows from the violated due even for a holder of public office. -/
theorem a_prince_who_violates_a_subjects_due_owes_restitution_under_the_same_principle_as_others
    {A : Type}
    (officialTaking violatesDue owesReturn : A → Prop)
    (unjustExaction : A)
    (office : officialTaking unjustExaction)
    (wrong : violatesDue unjustExaction)
    (reparation : ∀ a, violatesDue a → owesReturn a) :
    ∃ a, officialTaking a ∧ owesReturn a := Aquinas.JusticeAndPossession.public_office_does_not_make_an_unjust_seizure_just officialTaking violatesDue owesReturn unjustExaction office wrong reparation

end Aquinas.ExtremeNeedCivilTitleAndPublicRestitutionDisputed
