import Scholasticism.Aquinas.TheObjectOfDishonorAndTheSpecificationOfASacredWrongDisputed

namespace Aquinas.GroundsOfConsecrationAndTheEndsOfCorrectionDisputed

/-- II-II.99.3, arg. 1. The objector grants that material variation under a single formal description leaves the species unchanged. Different species would then require rejecting the assumption of one common ground throughout. -/
theorem the_objection_from_material_variation_turns_on_an_identical_ground_of_sanctity
    {O K S : Type}
    (ground : O → K)
    (species : O → S)
    (first second : O)
    (sameGround : ground first = ground second)
    (specification : ∀ a c, ground a = ground c → species a = species c) :
    species first = species second := specification first second sameGround

/-- II-II.99.3, arg. 2. The objection treats material and religious classifications as one. If sharing the religious classification implied sharing the material classification, different material kinds would entail distinct religious classifications. -/
theorem the_claim_of_contradictory_specific_differences_requires_a_single_criterion_of_identity
    {A K S : Type}
    (material : A → K)
    (religious : A → S)
    (first second : A)
    (different : material first ≠ material second)
    (oneCriterion : ∀ a c, religious a = religious c → material a = material c) :
    religious first ≠ religious second := fun h => different (oneCriterion first second h)

/-- II-II.99.3, arg. 3. The objection appeals to the harm that every sin does to its agent. The generalization to sacrilege needs that injury to oneself always directly affect the person’s consecration. -/
theorem the_inference_from_every_fault_of_a_consecrated_person_to_sacrilege_requires_an_extra_object_premise
    {A : Type}
    (sinOfConsecrated harmsAgent opposesConsecration : A → Prop)
    (harm : ∀ a, sinOfConsecrated a → harmsAgent a)
    (transfer : ∀ a, harmsAgent a → opposesConsecration a) :
    ∀ a, sinOfConsecrated a → opposesConsecration a := fun a h => transfer a (harm a h)

/-- II-II.99.3, s. c.. Act and habit are distinguished by their objects. The contrary applies this principle to the sacred object, understood according to the relevant kind of sanctity. -/
theorem the_contrary_classifies_the_act_through_its_object_under_the_relevant_description
    {A O K S : Type}
    (objectOf : A → O)
    (kindOfSanctity : O → K)
    (wrongSpecies : A → S)
    (act other : A)
    (different : kindOfSanctity (objectOf act) ≠ kindOfSanctity (objectOf other))
    (specification : ∀ a c, wrongSpecies a = wrongSpecies c → kindOfSanctity (objectOf a) = kindOfSanctity (objectOf c)) :
    wrongSpecies act ≠ wrongSpecies other := fun h => different (specification act other h)

/-- II-II.99.3, ad 1. Aquinas responds that the distinction among sacred objects includes a difference in the ground of their sanctity. The examples of persons and places defeat the premise that every such ground is identical. -/
theorem places_and_persons_can_be_consecrated_on_different_grounds
    {O K : Type}
    (ground : O → K)
    (sacred : O → Prop)
    (person place : O)
    (firstSacred : sacred person)
    (secondSacred : sacred place)
    (orderOfWorship : ground person ≠ ground place) :
    ¬ (∀ a c, sacred a → sacred c → ground a = ground c) := fun h => orderOfWorship (h person place firstSacred secondSacred)

/-- II-II.99.3, ad 2. The reply illustrates its argument by Socrates and Plato sharing the kind animal while differing in color on the example’s hypothesis. In the application the two classifications are the material act and the formal religious wrong. -/
theorem agreement_in_kind_under_one_description_is_compatible_with_difference_under_another
    {A S C : Type}
    (species : A → S)
    (color : A → C)
    (socrates plato : A)
    (sameAnimalKind : species socrates = species plato)
    (exampleColors : color socrates ≠ color plato) :
    ¬ (∀ a b, species a = species b → color a = color b) := fun h => exampleColors (h socrates plato sameAnimalKind)

/-- II-II.99.3, ad 3. Aquinas reads the saying ascribed to Jerome as allowing an incidental sense. For sacrilege in the strict sense his argument also needs direct opposition to the consecration. -/
theorem the_condition_that_the_agent_is_consecrated_is_weaker_than_direct_opposition_to_that_consecration
    {A : Type}
    (byConsecrated directlyOpposes formalSacrilege : A → Prop)
    (incidental : A)
    (agent : byConsecrated incidental)
    (notDirected : ¬ directlyOpposes incidental)
    (strictScope : ∀ a, formalSacrilege a → directlyOpposes a) :
    byConsecrated incidental ∧ ¬ formalSacrilege incidental := ⟨agent, fun h => notDirected (strictScope incidental h)⟩

/-- II-II.99.4, arg. 1. The objector appeals to historical civil punishment for a crime. The exclusion of a financial sanction needs its additional general premise on which sanctions attach to crimes. -/
theorem the_first_penalty_objection_treats_a_civil_practice_as_excluding_every_monetary_penalty
    {A : Type}
    (criminal pecuniary : A → Prop)
    (caseOfSacrilege : A)
    (historicalClassification : criminal caseOfSacrilege)
    (exclusive : ∀ a, criminal a → ¬ pecuniary a) :
    ¬ pecuniary caseOfSacrilege := exclusive caseOfSacrilege historicalClassification

/-- II-II.99.4, arg. 2. The objection interprets Nahum 1 as a universal exclusion of two responses to one fault. An existing ecclesial sanction then excludes an additional fine on that reading. -/
theorem the_appeal_to_nahum_excludes_a_fine_only_under_a_reading_that_prohibits_a_second_response
    {A : Type}
    (ecclesialResponse additionalFine : A → Prop)
    (offense : A)
    (existing : ecclesialResponse offense)
    (proposedReading : ∀ a, ¬ (ecclesialResponse a ∧ additionalFine a)) :
    ¬ additionalFine offense := fun h => proposedReading offense ⟨existing, h⟩

/-- II-II.99.4, arg. 3. The objection reads Paul’s disavowal of an occasion for avarice in 1 Thessalonians 2 against the practice. It needs a judgment about the motive or occasion supplied by a particular levy. -/
theorem the_charge_of_avarice_requires_a_link_between_exacting_money_and_the_motive_of_gain
    {A : Type}
    (levy occasionForAvarice incompatibleWithPaul : A → Prop)
    (charge : A)
    (pecuniary : levy charge)
    (suspicion : ∀ a, levy a → occasionForAvarice a)
    (apostolicStandard : ∀ a, occasionForAvarice a → incompatibleWithPaul a) :
    incompatibleWithPaul charge := apostolicStandard charge (suspicion charge pecuniary)

/-- II-II.99.4, s. c.. The contrary cites a pecuniary assessment in the historical canons. That textual example refutes the descriptive claim that no such assessment occurs there. -/
theorem the_cited_medieval_canon_is_an_instance_of_a_financial_penalty_for_sacrilege
    {R : Type}
    (concernsSacrilege statesFinancialPenalty : R → Prop)
    (canon : R)
    (subject : concernsSacrilege canon)
    (assessment : statesFinancialPenalty canon) :
    ¬ (∀ r, concernsSacrilege r → ¬ statesFinancialPenalty r) := fun h => h canon subject assessment

/-- II-II.99.4, ad 1. Aquinas describes the historical ecclesial response as exclusion and declines to attribute the civil capital sanction to the Church. Assignment of a civil response cannot by itself identify the authority imposing the ecclesial one. -/
theorem the_reply_distinguishes_the_authority_and_kind_of_the_civil_and_ecclesial_responses
    {A S : Type}
    (usesResponse : A → S → Prop)
    (church civil : A)
    (historicalCivilSanction : S)
    (civilPractice : usesResponse civil historicalCivilSanction)
    (ecclesialBoundary : ¬ usesResponse church historicalCivilSanction) :
    church ≠ civil := fun h => ecclesialBoundary (h ▸ civilPractice)

/-- II-II.99.4, ad 2. Aquinas’s reply about two responses relies on the distinction in the answer between correspondence and deterrence. Indifference can make a corresponding response ineffective through the loss it entails. -/
theorem correspondence_to_an_offense_and_a_corrective_effect_need_not_belong_to_the_same_response
    {A : Type}
    (correspondsToOffense valuedByOffender detersThroughLoss : A → Prop)
    (exclusion : A)
    (correspondence : correspondsToOffense exclusion)
    (indifference : ¬ valuedByOffender exclusion)
    (effect : ∀ a, detersThroughLoss a → valuedByOffender a) :
    ∃ a, correspondsToOffense a ∧ ¬ detersThroughLoss a := Aquinas.SacredThingsAndReverence.a_corresponding_sanction_can_lack_a_deterrent_effect correspondsToOffense valuedByOffender detersThroughLoss exclusion correspondence indifference effect

/-- II-II.99.4, ad 3. The reply distinguishes the reason for collection. Its assessment of the historical practice depends on whether it serves a genuine corrective purpose. The bare fact that money changes hands cannot decide between the cases. -/
theorem a_payment_for_correction_and_one_taken_without_reason_have_different_grounds
    {A : Type}
    (financial reasonablePurpose : A → Prop)
    (corrective arbitrary : A)
    (firstLevy : financial corrective)
    (secondLevy : financial arbitrary)
    (correction : reasonablePurpose corrective)
    (noCause : ¬ reasonablePurpose arbitrary) :
    ¬ (∀ a c, financial a → financial c → (reasonablePurpose a ↔ reasonablePurpose c)) := fun h => noCause ((h corrective arbitrary firstLevy secondLevy).mp correction)

end Aquinas.GroundsOfConsecrationAndTheEndsOfCorrectionDisputed
