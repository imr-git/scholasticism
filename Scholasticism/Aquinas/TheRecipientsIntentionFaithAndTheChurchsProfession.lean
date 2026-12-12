import Scholasticism.Aquinas.TheTimingOfBaptismAndTheDispositionsOfAdultCandidates

namespace Aquinas.TheRecipientsIntentionFaithAndTheChurchsProfession

/-- III.68.7, arg. 1. The objection calls the baptized person a patient and assigns intention only to an agent. Excluding a required intention in the patient involves assuming that reception cannot itself be voluntary. -/
theorem treating_every_recipient_as_a_merely_passive_subject_would_remove_a_condition_on_voluntary_reception
    {P : Type}
    (adult : P)
    (receives requiresIntent : P → Prop)
    (patient : receives adult)
    (merelyPassive : ∀ p, receives p → ¬ requiresIntent p) :
    ¬ requiresIntent adult := merelyPassive _ patient

/-- III.68.7, ad 1. Aquinas describes justification of a person with the use of choice as a voluntary reception. One can be both the recipient of the gift and the subject of the will needed to receive it. Passivity in the first respect does not exclude intention in the second. -/
theorem reception_of_another_agents_gift_can_call_for_consent_of_the_person_receiving_it
    {P : Type}
    (adult : P)
    (receives voluntaryReception intends : P → Prop)
    (caseGiven : receives adult ∧ voluntaryReception adult)
    (natureOfAct : ∀ p, voluntaryReception p → intends p) :
    receives adult ∧ intends adult := ⟨caseGiven.1,natureOfAct _ caseGiven.2⟩

/-- III.68.7, arg. 2. The objection compares a known omission in the form with an unobserved intention and worries that any recipient could seek another baptism. That consequence needs a rule transferring a lack of knowledge to an established want. -/
theorem an_unobserved_intention_would_make_repetition_available_to_everyone_only_if_doubt_were_equated_with_an_established_defect
    {P : Type}
    (candidate : P)
    (unverified establishedMissing repeatUnconditionally : P → Prop)
    (doubt : unverified candidate)
    (epistemic : ∀ p, unverified p → establishedMissing p)
    (proposed : ∀ p, establishedMissing p → repeatUnconditionally p) :
    repeatUnconditionally candidate := proposed _ (epistemic _ doubt)

/-- III.68.7, ad 2. Aquinas distinguishes known absence of the required intention from doubt. He recalls the two branches previously stated for doubtful baptism. The conditional rule covers either possibility without having to decide which is true. -/
theorem uncertainty_about_the_adults_intention_calls_for_the_conditional_form_already_distinguished_from_unconditional_repetition
    {P : Type}
    (previouslyBaptized giveNow : P → Prop)
    (condition : ∀ p, giveNow p ↔ ¬ previouslyBaptized p) :
    (∀ p, previouslyBaptized p → ¬ giveNow p) ∧ (∀ p, ¬ previouslyBaptized p → giveNow p) := Aquinas.OneWashingItsModesAndItsNonrepetition.the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history previouslyBaptized giveNow condition

/-- III.68.7, arg. 3. The objection transfers absence of intention from the contracting of original fault to its removal. To infer a general absence of any voluntary condition it must assume that the mode of a cure simply reproduces the mode of acquisition. -/
theorem the_involuntary_origin_of_an_inherited_fault_does_not_set_the_mode_of_every_remedy_unless_origin_and_cure_are_required_to_match
    {C : Type}
    (inherited : C)
    (incurredWithoutChoice curedWithoutIntention : C → Prop)
    (origin : incurredWithoutChoice inherited)
    (symmetry : ∀ c, incurredWithoutChoice c → curedWithoutIntention c) :
    curedWithoutIntention inherited := symmetry _ origin

/-- III.68.7, ad 3. Aquinas grants that inherited fault is acquired without a personal act. An adult can also present actual faults caused by intention. A single such case refutes the exhaustive description on which the objection proceeds. -/
theorem voluntarily_committed_faults_prevent_restricting_every_fault_addressed_in_baptism_to_the_involuntary_inherited_case
    {F : Type}
    (actual : F)
    (addressed voluntary : F → Prop)
    (caseGiven : addressed actual ∧ voluntary actual) :
    ¬ (∀ f, addressed f → ¬ voluntary f) := fun all => all _ caseGiven.1 caseGiven.2

/-- III.68.7, s. c.. The contrary authority appeals to the ecclesial practice of asking for baptism. Aquinas interprets an adult’s sincere petition as a profession of intention to receive. The visible request is evidence under that sincerity condition. -/
theorem the_ritual_petition_expresses_the_adults_intention_whose_object_is_the_reception_of_baptism
    {P : Type}
    (candidate : P)
    (sincerelyAsks intends : P → Prop)
    (request : sincerelyAsks candidate)
    (meaning : ∀ p, sincerelyAsks p → intends p) :
    ∃ p, sincerelyAsks p ∧ intends p := ⟨candidate,request,meaning _ request⟩

/-- III.68.8, arg. 1. The objection infers from the conjunction of faith and baptism in the promise of salvation that no sacrament can be received without faith. The inference requires identifying the conditions for the ultimate saving effect with those for the signified mark. -/
theorem the_salvation_clause_in_mark_sixteen_would_make_faith_a_condition_of_receiving_the_mark_if_every_mark_already_entailed_salvation
    {P : Type}
    (receivesMark saved rightFaith : P → Prop)
    (bridge : ∀ p, receivesMark p → saved p)
    (faith : ∀ p, saved p → rightFaith p) :
    ∀ p, receivesMark p → rightFaith p := fun p h => faith p (bridge p h)

/-- III.68.8, ad 1. Aquinas stresses that the Gospel clause speaks of being saved. His determination’s distinction between character and grace allows the outward sacrament and its mark without its ultimate effect where the adult lacks right faith. -/
theorem a_case_with_character_and_without_saving_fruit_preserves_the_distinction_in_the_promise_of_mark_sixteen
    {P : Type}
    (candidate : P)
    (receivesCharacter rightFaith receivesGrace : P → Prop)
    (mark : receivesCharacter candidate)
    (belief : ¬ rightFaith candidate)
    (grace : ∀ p, receivesGrace p → rightFaith p) :
    receivesCharacter candidate ∧ ¬ receivesGrace candidate := Aquinas.Tertia.baptismal_character_and_grace_have_different_recipient_conditions P candidate receivesCharacter rightFaith receivesGrace mark belief grace

/-- III.68.8, arg. 2. The ritual question must have a purpose. The objector argues for faith as a condition of baptism, without settling which effect the question addresses. A valid inference to the stronger claim would need to exclude the alternative purpose. -/
theorem the_purpose_of_asking_about_faith_cannot_by_itself_fix_whether_the_question_serves_validity_or_saving_fruit
    {Q : Type}
    (questionGiven : Q)
    (purposeful addressesValidity addressesFruit : Q → Prop)
    (custom : purposeful questionGiven)
    (division : ∀ q, purposeful q → addressesValidity q ∨ addressesFruit q)
    (excluded : ¬ addressesFruit questionGiven) :
    addressesValidity questionGiven := (division _ custom).elim id (fun h => (excluded h).elim)

/-- III.68.8, ad 2. Isaiah supplies cleansing as the end sought. Aquinas cites Augustine’s comparison of the Church to paradise to distinguish access to its baptism from enjoyment of beatitude apart from its communion. The proof represents the formal difference between a sign received and an absent fruit. -/
theorem aiming_at_remission_gives_the_question_about_faith_a_purpose_even_if_reception_outside_ecclesial_communion_can_lack_saving_fruit
    {P : Type}
    (candidate : P)
    (receivedSign hasFaith receivesFruit : P → Prop)
    (outside : receivedSign candidate ∧ ¬ hasFaith candidate)
    (purpose : ∀ p, receivesFruit p → hasFaith p) :
    receivedSign candidate ∧ ¬ receivesFruit candidate := ⟨outside.1,fun h => outside.2 (purpose _ h)⟩

/-- III.68.8, arg. 3. The objection joins the duty of intention to Ephesians 3 on Christ’s indwelling by faith. To make doctrinal accuracy in every article necessary to receiving the rite, it must impose that degree of accuracy on every intention to receive. -/
theorem requiring_intention_implies_right_belief_about_every_article_only_if_intending_the_rite_requires_complete_doctrinal_accuracy
    {P : Type}
    (receives intends rightOnAll : P → Prop)
    (intention : ∀ p, receives p → intends p)
    (restriction : ∀ p, intends p → rightOnAll p) :
    ∀ p, receives p → rightOnAll p := fun p h => restriction p (intention p h)

/-- III.68.8, ad 3. Aquinas first distinguishes other articles of faith, then makes the stronger point that an adult can err about this sacrament and still intend in general to receive it as the Church gives it. The proof tests the sufficiency of that general intention for this particular condition. -/
theorem a_general_intention_to_receive_what_christ_instituted_can_persist_despite_error_about_the_rite
    {P : Type}
    (candidate : P)
    (generalIntention correctAccount intends : P → Prop)
    (errorGiven : generalIntention candidate ∧ ¬ correctAccount candidate)
    (scopeGiven : ∀ p, generalIntention p → intends p) :
    intends candidate ∧ ¬ (∀ p, intends p → correctAccount p) := by
  have intent := scopeGiven _ errorGiven.1
  exact ⟨intent,fun all => errorGiven.2 (all _ intent)⟩

/-- III.68.8, arg. 4. The objection treats persistence in unbelief as a case of persistence in sin. The rule against knowingly admitting such a candidate follows on its premises. The reply separately asks what the recipient obtains if the act is performed. -/
theorem the_rule_against_admitting_a_persistently_unwilling_candidate_concerns_administration_before_it_concerns_an_alleged_invalidity
    {P : Type}
    (candidate : P)
    (refusesChange shouldAdmit : P → Prop)
    (obstinacy : refusesChange candidate)
    (policy : ∀ p, refusesChange p → ¬ shouldAdmit p) :
    ¬ shouldAdmit candidate := policy _ obstinacy

/-- III.68.8, ad 4. Aquinas distinguishes when one should confer baptism, whether the sacrament is received if given, and whether it yields its ultimate saving fruit. The contradiction disappears when these three predicates are kept distinct. -/
theorem a_ministers_duty_to_withhold_and_the_possibility_of_receiving_the_mark_are_distinct_judgments_about_one_case
    {P : Type}
    (candidate : P)
    (shouldAdmit receivesMark receivesFruit : P → Prop)
    (caseGiven : ¬ shouldAdmit candidate ∧ receivesMark candidate ∧ ¬ receivesFruit candidate) :
    ¬ (∀ p, receivesMark p → shouldAdmit p) ∧ ¬ (∀ p, receivesMark p → receivesFruit p) := ⟨fun all => caseGiven.1 (all _ caseGiven.2.1),fun all => caseGiven.2.2 (all _ caseGiven.2.1)⟩

/-- III.68.8, s. c.. Gregory’s letter to Quiricus gives chrism, laying on of hands or a profession of faith as ways of receiving certain returning people. Aquinas reasons from recognition of their existing baptism to a distinction between renewed communion and a first sacramental mark. -/
theorem gregorys_reconciliation_of_a_person_previously_baptized_outside_communion_presupposes_a_real_baptism_before_reconciliation
    {P : Type}
    (returning : P)
    (baptized recognizedUponReturn previouslyRight : P → Prop)
    (reception : recognizedUponReturn returning ∧ ¬ previouslyRight returning)
    (presupposition : ∀ p, recognizedUponReturn p → baptized p) :
    baptized returning ∧ ¬ (∀ p, baptized p → previouslyRight p) := by
  have previous := presupposition _ reception.1
  exact ⟨previous,fun all => reception.2 (all _ previous)⟩

/-- III.68.9, arg. 1. The objection combines the earlier rule about intention with an infant’s inability to make a personal decision. The conclusion requires imposing the same personal operation on every recipient. -/
theorem the_adult_intention_requirement_would_exclude_an_infant_if_it_applied_identically_before_the_use_of_choice
    {P : Type}
    (infant : P)
    (personallyIntends canReceive : P → Prop)
    (incapacity : ¬ personallyIntends infant)
    (sameRequirement : ∀ p, canReceive p → personallyIntends p) :
    ¬ canReceive infant := fun h => incapacity (sameRequirement _ h)

/-- III.68.9, ad 1. Aquinas draws on Augustine’s account of the Church lending her mouth to infants and extends the pattern to renunciation and intention. The Master IV.6 gives a paired distinction of sacramental naming and present assent. The conclusion concerns what the naming licenses one to infer about the child. -/
theorem a_child_can_be_called_faithful_through_the_churchs_profession_without_a_present_personal_act
    {P : Type}
    (child : P)
    (signOfFaith calledFaithful actualBelief : P → Prop)
    (reception : signOfFaith child)
    (immaturity : ¬ actualBelief child)
    (sacramentalName : ∀ p, signOfFaith p → calledFaithful p) :
    calledFaithful child ∧ ¬ (∀ p, calledFaithful p → actualBelief p) := Lombard.a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief child signOfFaith calledFaithful actualBelief reception immaturity sacramentalName

/-- III.68.9, arg. 2. The objection observes that parents can lack faith and denies present personal assent in the child. Its conclusion requires a two-way exhaustive division excluding presentation in the faith of the Church as a whole. -/
theorem the_parents_unbelief_would_block_the_childs_reception_if_the_parents_private_faith_were_the_only_possible_faith_of_presentation
    {P : Type}
    (infant : P)
    (consents parentsBelieve canReceive : P → Prop)
    (infancy : ¬ consents infant)
    (household : ¬ parentsBelieve infant)
    (division : ∀ p, canReceive p → consents p ∨ parentsBelieve p) :
    ¬ canReceive infant := fun h => (division _ h).elim infancy household

/-- III.68.9, ad 2. Augustine’s letter to Boniface places the presentation in the whole society of the faithful. Aquinas adds Ezekiel 18 on personal fault. Where the infant has not consented to a later parental action, the fault of that action cannot be assigned to the child by the stated rule. -/
theorem presentation_by_the_whole_church_distinguishes_the_parents_unbelief_from_the_infants_own_unconsented_fault
    {P : Type}
    (child : P)
    (presentedInChurchFaith consentsToParentsAct bearsItsFault : P → Prop)
    (infancy : presentedInChurchFaith child ∧ ¬ consentsToParentsAct child)
    (moralAgency : ∀ p, bearsItsFault p → consentsToParentsAct p) :
    presentedInChurchFaith child ∧ ¬ bearsItsFault child := ⟨infancy.1,fun h => infancy.2 (moralAgency _ h)⟩

/-- III.68.9, arg. 3. The objection reads 1 Peter 3 as describing a personal act to be performed by each recipient. Its inference depends on ruling out an answer made on behalf of the child and a habitual good distinct from a present act. -/
theorem reading_the_question_of_a_good_conscience_as_a_present_intelligent_answer_by_each_recipient_would_exclude_infants
    {P : Type}
    (infant : P)
    (presentlyAnswers eligible : P → Prop)
    (infancy : ¬ presentlyAnswers infant)
    (immediateAct : ∀ p, eligible p → presentlyAnswers p) :
    ¬ eligible infant := fun h => infancy (immediateAct _ h)

/-- III.68.9, ad 3. Others profess the faith of the Church on the child’s behalf. Aquinas also ascribes habitual goodness through justifying grace to the child. The two claims can hold without ascribing an actual conscious answer to the infant. -/
theorem profession_made_for_the_child_and_a_habituated_good_in_the_child_have_distinct_bearers_and_modes
    {P : Type}
    (sponsor child : P)
    (answers habitOfGoodness : P → Prop)
    (office : answers sponsor)
    (infant : ¬ answers child ∧ habitOfGoodness child) :
    sponsor ≠ child ∧ (habitOfGoodness child ∧ ¬ answers child) := ⟨fun eqn => infant.1 (eqn ▸ office),infant.2,infant.1⟩

/-- III.68.9, s. c.. Dionysius invokes apostolic reception of infants. Aquinas’s determination adds the benefit of education from childhood. The present consequence combines the received case and its ecclesial faith with the determination’s account of incorporation. -/
theorem dionysiuss_report_of_apostolic_admission_of_infants_gives_an_exception_to_requiring_a_personal_profession_from_every_recipient
    {P : Type}
    (infant : P)
    (churchFaith personallyProfesses member : P → Prop)
    (church : churchFaith infant)
    (infancy : ¬ personallyProfesses infant)
    (incorporation : ∀ p, churchFaith p → member p) :
    member infant ∧ ¬ personallyProfesses infant := Aquinas.Tertia.membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith P infant churchFaith personallyProfesses member church infancy incorporation

end Aquinas.TheRecipientsIntentionFaithAndTheChurchsProfession
