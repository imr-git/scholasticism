import Scholasticism.Aquinas.BodilyIntegrityCorrectionAndHouseholdAuthorityDisputed

namespace Aquinas.LibertyOfMovementAndTheReachOfAnInjuryDisputed

/-- II-II.65.3, arg. 1. The objection invokes the natural liberty of the human being. The article’s earlier account gives an exact distinction between free movement and bodily integrity. -/
theorem bodily_integrity_does_not_entail_liberty_of_movement_in_the_objectors_concern_about_confinement
    {P : Type}
    (physicalIntegrity freeMovement : P → Prop)
    (detained : P)
    (intact : physicalIntegrity detained)
    (libertyLost : ¬ freeMovement detained) :
    ¬ (∀ p, physicalIntegrity p → freeMovement p) := Aquinas.JusticeAndBodilyGoods.loss_of_freedom_of_movement_is_a_distinct_bodily_deprivation physicalIntegrity freeMovement detained intact libertyLost

/-- II-II.65.3, arg. 2. The objector moves from divine governance leaving people their counsel to a categorical judgment about human institutions. -/
theorem understanding_sirach_on_human_choice_as_an_unrestricted_ban_on_external_constraint_requires_an_additional_normative_premise
    {P : Type}
    (canDeliberate protectedFromEveryConstraint : P → Prop)
    (person : P)
    (sirach : canDeliberate person)
    (extension : ∀ p, canDeliberate p → protectedFromEveryConstraint p) :
    protectedFromEveryConstraint person := extension person sirach

/-- II-II.65.3, arg. 3. The objection tests the implication from the prevention of wrongdoing to unrestricted authority. A private person lacking an official trust fails the jurisdictional condition. -/
theorem a_duty_to_prevent_a_wrong_does_not_in_itself_give_every_person_general_public_jurisdiction
    {P : Type}
    (holdsPublicTrust entitledByOffice : P → Prop)
    (privatePerson : P)
    (privateStanding : ¬ holdsPublicTrust privatePerson)
    (commission : ∀ p, entitledByOffice p → holdsPublicTrust p) :
    ¬ entitledByOffice privatePerson := Aquinas.JusticeAndLife.care_for_a_community_does_not_belong_to_every_private_person_as_an_office holdsPublicTrust entitledByOffice privatePerson privateStanding commission

/-- II-II.65.3, s. c.. The contrary cites Leviticus 24 on custody. The historical case refutes a claim of complete absence from the cited law, without determining a present authority. -/
theorem the_leviticus_narrative_provides_a_particular_instance_in_the_historical_legal_text_cited_by_aquinas
    {C : Type}
    (inNarrative concernsCustody : C → Prop)
    (citedCase : C)
    (leviticus : inNarrative citedCase ∧ concernsCustody citedCase) :
    ¬ (∀ c, inNarrative c → ¬ concernsCustody c) := fun h => h citedCase leviticus.1 leviticus.2

/-- II-II.65.3, ad 1. The reply reasons from an alleged misuse to the scope of external liberty under judgment. The model records the distinction between deliberative agency and freedom of movement. -/
theorem aquinas_distinguishes_the_capacity_for_free_choice_from_the_unrestricted_continuance_of_every_external_liberty
    {P : Type}
    (deliberates movesFreely : P → Prop)
    (person : P)
    (judicialCase : deliberates person ∧ ¬ movesFreely person) :
    ¬ (∀ p, deliberates p → movesFreely p) := fun h => judicialCase.2 (h person judicialCase.1)

/-- II-II.65.3, ad 2. Aquinas reads Job 5 as correcting the unrestricted implication from human counsel to the execution of every plan. -/
theorem the_reference_to_job_is_consistent_with_leaving_some_acts_unimpeded_and_frustrating_others
    {A : Type}
    (planned carriedOut : A → Prop)
    (frustrated permitted : A)
    (job : planned frustrated ∧ ¬ carriedOut frustrated)
    (allowed : planned permitted ∧ carriedOut permitted) :
    (∃ a, planned a ∧ carriedOut a) ∧ ¬ (∀ a, planned a → carriedOut a) := ⟨⟨permitted, allowed⟩, fun h => job.2 (h frustrated job.1)⟩

/-- II-II.65.3, ad 3. The reply distinguishes a limited interruption from a continuing restriction that also prevents legitimate activities. The inference concerns the range of claimed authority. -/
theorem authority_over_a_single_immediate_situation_does_not_entail_general_control_of_another_persons_activities
    {P A : Type}
    (authorized : P → A → Prop)
    (person : P)
    (limited generalRestriction : A)
    (narrow : authorized person limited)
    (boundary : ¬ authorized person generalRestriction) :
    authorized person limited ∧ ¬ (∀ a, authorized person a) := ⟨narrow, fun h => boundary (h generalRestriction)⟩

/-- II-II.65.4, arg. 1. The objection compares injury suffered through a relation with the same person’s direct injury. Its premise concerns one recipient of harm. -/
theorem lesser_indirect_harm_to_one_person_does_not_answer_the_separate_question_of_harm_to_a_second_person
    {P A : Type}
    (loss : P → A → Nat)
    (relative : P)
    (direct indirect : A)
    (comparison : loss relative indirect < loss relative direct) :
    ¬ (loss relative direct ≤ loss relative indirect) := by omega

/-- II-II.65.4, arg. 2. The objection invokes Sirach 35 on the widow and orphan to distinguish vulnerability from the number of separately affected persons. -/
theorem a_person_without_a_family_protector_can_suffer_a_serious_wrong_on_grounds_independent_of_the_number_of_relatives_affected
    {P : Type}
    (lacksProtector exposedToSeriousLoss : P → Prop)
    (orphan : P)
    (sirachCase : lacksProtector orphan ∧ exposedToSeriousLoss orphan) :
    ¬ (∀ p, lacksProtector p → ¬ exposedToSeriousLoss p) := fun h => h orphan sirachCase.1 sirachCase.2

/-- II-II.65.4, arg. 3. The objection locates the voluntariness of the immediate person separately from the will of a person related to that person. -/
theorem the_distinct_wills_of_two_related_people_can_differ_about_one_occurrence
    {P A : Type}
    (consents : P → A → Prop)
    (first second : P)
    (event : A)
    (firstWill : consents first event)
    (secondWill : ¬ consents second event) :
    first ≠ second := fun h => secondWill (h ▸ firstWill)

/-- II-II.65.4, s. c.. The contrary cites Deuteronomy 28 and treats the parent’s grief as an additional relation to the same adverse event. The earlier theorem supplies distinct bearers of injury. -/
theorem the_deuteronomy_image_extends_the_injury_of_lost_children_to_the_parent_who_witnesses_the_loss
    {A P : Type}
    (injuredBy : P → A → Prop)
    (person relative : P)
    (event : A)
    (immediate : injuredBy person event)
    (relational : injuredBy relative event)
    (distinct : person ≠ relative) :
    ∃ p q, injuredBy p event ∧ injuredBy q event ∧ p ≠ q := Aquinas.JusticeAndBodilyGoods.an_injury_can_reach_a_second_person_through_a_relationship injuredBy person relative event immediate relational distinct

/-- II-II.65.4, ad 1. This numerical instance keeps the restriction to otherwise comparable magnitudes. -/
theorem a_positive_relational_loss_adds_to_an_immediate_loss_even_when_the_relational_loss_is_smaller
    (immediate relational : Nat) (positive : 0 < relational) (smaller : relational < immediate) :
    relational < immediate ∧ immediate < immediate + relational := by omega

/-- II-II.65.4, ad 2. The reply gives two reasons to stress the case of widows and orphans, opposition to mercy and the lack of someone to alleviate the loss. The theorem concerns the second reason. -/
theorem loss_of_available_relief_can_make_an_injury_more_burdensome_for_someone_without_a_protector
    {P : Type}
    (lacksRelief bearsUnrelievedBurden : P → Prop)
    (vulnerable : P)
    (absence : lacksRelief vulnerable)
    (effectOfLoss : ∀ p, lacksRelief p → bearsUnrelievedBurden p) :
    bearsUnrelievedBurden vulnerable := effectOfLoss vulnerable absence

/-- II-II.65.4, ad 3. The reply distinguishes two persons’ wills within Aquinas’s medieval marital example. The proof isolates this distinction without treating one person’s consent as authorization for another. -/
theorem the_consent_of_one_person_does_not_supply_the_consent_of_another_distinct_person_in_the_same_event
    {P A : Type}
    (consents : P → A → Prop)
    (first second : P)
    (event : A)
    (firstWill : consents first event)
    (otherWill : ¬ consents second event) :
    ¬ (∀ p, consents first event → consents p event) := fun h => otherWill (h second firstWill)

end Aquinas.LibertyOfMovementAndTheReachOfAnInjuryDisputed
