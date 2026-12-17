import Scholasticism.Aquinas.OneSenseDifferentEndsAndTheMoralInterpretationOfAnOutwardSignDisputed

namespace Aquinas.EnduringPurposeAndTheDistributionOfDutiesDisputed

/-- II-II.152.1, arg. 1. Augustine’s definition speaks of abiding meditation. To exclude a bodily object from the definition one must infer that the object has the same subject as the act of intending. A distinction between bearer and object invalidates that general rule. -/
theorem an_intention_that_belongs_to_the_mind_can_have_a_bodily_action_as_its_object
    {I X : Type}
    (bearer objectOf : I → X)
    (dedication : I)
    (soul body : X)
    (mind : bearer dedication = soul)
    (matter : objectOf dedication = body)
    (distinction : soul ≠ body) :
    ¬ (∀ i, bearer i = objectOf i) := fun h => distinction (mind.symm.trans ((h dedication).trans matter))

/-- II-II.152.1, arg. 2. The argument carries the earlier Augustinian description of modesty into the definition of virginity. The preceding distinction between the subject and the matter explains how both assertions can be maintained. -/
theorem augustines_location_of_a_virtue_in_the_soul_does_not_displace_its_bodily_matter
    {V X : Type}
    (subject matter : V → X)
    (virtue : V)
    (soul body : X)
    (bearer : subject virtue = soul)
    (material : matter virtue = body)
    (distinction : soul ≠ body) :
    subject virtue ≠ matter virtue := Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed.a_disposition_can_have_the_soul_as_subject_and_bodily_conduct_as_its_matter subject matter virtue soul body bearer material distinction

/-- II-II.152.1, arg. 3. Augustine’s example concerns bodily change in a person whose dedication endures. That instance suffices to disprove necessity of the supposed sign. The argument gives no warrant for inferring sexual history or virtue from anatomy. -/
theorem augustines_accidental_injury_case_rules_out_a_bodily_mark_as_a_necessary_condition_of_dedication
    {P : Type}
    (bodilyMark dedicated : P → Prop)
    (person : P)
    (witness : dedicated person)
    (incident : ¬ bodilyMark person) :
    ¬ (∀ p, dedicated p → bodilyMark p) := fun h => incident (h person witness)

/-- II-II.152.1, arg. 4. The objector contrasts an involuntary response during sleep or waking with the action ordinarily named in Augustine’s description. The two descriptions have different extensions. -/
theorem an_involuntary_bodily_response_outside_intercourse_disproves_the_proposed_equivalence_of_events
    {A : Type}
    (bodilyResponse intercourse : A → Prop)
    (episode : A)
    (response : bodilyResponse episode)
    (circumstance : ¬ intercourse episode) :
    ¬ (∀ a, bodilyResponse a ↔ intercourse a) := fun h => circumstance ((h episode).1 response)

/-- II-II.152.1, s. c.. The contrary quotes Augustine on a dedication made to the creator of soul and body. The object committed and the recipient of the commitment occupy different places in the description. -/
theorem augustines_language_of_consecration_includes_both_an_object_committed_and_the_one_to_whom_it_is_committed
    {A X : Type}
    (objectOf recipient : A → X)
    (dedication : A)
    (createdGood creator : X)
    (matter : objectOf dedication = createdGood)
    (endOfVow : recipient dedication = creator)
    (distinction : createdGood ≠ creator) :
    objectOf dedication ≠ recipient dedication := fun h => distinction (matter.symm.trans (h.trans endOfVow))

/-- II-II.152.1, ad 1. Aquinas understands perpetual as the intended duration of the resolution. A time when it remains intended without occupying attention refutes the reading that makes uninterrupted actual thought necessary. -/
theorem a_purpose_to_persevere_at_every_future_time_does_not_require_conscious_attention_at_every_time
    {T : Type}
    (perseveranceIntended consciouslyThinking : T → Prop)
    (sleeping : T)
    (standing : ∀ t, perseveranceIntended t)
    (sleep : ¬ consciouslyThinking sleeping) :
    perseveranceIntended sleeping ∧ ¬ (∀ t, consciouslyThinking t) := ⟨standing sleeping,fun h => sleep (h sleeping)⟩

/-- II-II.152.1, ad 2. Aquinas reads Augustine’s description of continence through the distinction of formal subject and material object. Nothing in the difference of those respects prevents predication of both of the same dedication. -/
theorem a_dedication_spiritual_in_its_form_can_be_kept_in_bodily_conduct
    {A : Type}
    (chosenForGod embodied expressesPiety : A → Prop)
    (dedication : A)
    (choice : chosenForGod dedication)
    (material : embodied dedication)
    (formal : ∀ a, chosenForGod a → expressesPiety a) :
    expressesPiety dedication ∧ embodied dedication := ⟨formal dedication choice,material⟩

/-- II-II.152.1, ad 3. Aquinas compares an accidental injury with an injury elsewhere in the body. Both-before-and-after preservation of an intention is compatible with a physical change, so change in the second respect need not imply change in the first. -/
theorem an_accidental_bodily_change_need_not_alter_a_purpose_that_remains_in_the_will
    {T : Type}
    (sign purpose : T → Prop)
    (before after : T)
    (earlier : sign before ∧ purpose before)
    (later : ¬ sign after ∧ purpose after) :
    (sign before ∧ ¬ sign after) ∧ (purpose before ∧ purpose after) := ⟨⟨earlier.1,later.1⟩,⟨earlier.2,later.2⟩⟩

/-- II-II.152.1, ad 4. Aquinas distinguishes intention from an involuntary bodily response in sleep, illness or assault. In the assault case the earlier rule about the moral subject applies even when an involuntary response is present. -/
theorem an_involuntary_bodily_response_during_an_assault_cannot_supply_the_victims_consent
    {P A : Type}
    (inflictedOn response consent losesDedicationBy : A → P → Prop)
    (assault : A)
    (person : P)
    (imposed : inflictedOn assault person)
    (physical : response assault person)
    (noConsent : ¬ consent assault person)
    (moralSubject : ∀ a p, losesDedicationBy a p → consent a p) :
    response assault person ∧ ¬ losesDedicationBy assault person := ⟨physical,(Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed.an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act inflictedOn consent losesDedicationBy assault person imposed noConsent moralSubject).2⟩

/-- II-II.152.2, arg. 1. The objector compares the Genesis commands concerning food and generation. The comparison proves an individual obligation only if a collective requirement is distributive over the individual persons concerned. -/
theorem the_analogy_between_eating_and_generation_needs_the_same_bearer_of_both_obligations
    {P : Type}
    (member reproduces : P → Prop)
    (first second : P)
    (belongs : member first ∧ member second)
    (service : reproduces first)
    (other : ¬ reproduces second) :
    (∃ p, member p ∧ reproduces p) ∧ ¬ (∀ p, member p → reproduces p) := ⟨⟨first,belongs.1,service⟩,fun h => other (h second belongs.2)⟩

/-- II-II.152.2, arg. 2. Aristotle’s description of insensibility concerns indiscriminate avoidance. Another pleasure accepted under right reason gives a witness against extending this description to the particular dedication. -/
theorem refraining_from_one_kind_of_pleasure_is_not_the_universal_avoidance_criticized_in_the_ethics
    {G : Type}
    (refrainsFrom : G → Prop)
    (first other : G)
    (restricted : refrainsFrom first)
    (accepted : ¬ refrainsFrom other) :
    refrainsFrom first ∧ ¬ (∀ g, refrainsFrom g) := ⟨restricted,fun h => accepted (h other)⟩

/-- II-II.152.2, arg. 3. The objection invokes Valerius Maximus and the report about Plato’s sacrifice. To establish intrinsic guilt of the life in question, civil punishment must itself entail moral wrongdoing in each instance. -/
theorem the_inference_from_a_civic_penalty_to_moral_guilt_assumes_the_infallibility_of_the_penal_practice
    {A : Type}
    (penalized morallyWrong : A → Prop)
    (conduct : A)
    (legal : penalized conduct)
    (mistakenPractice : ¬ morallyWrong conduct) :
    ¬ (∀ a, penalized a → morallyWrong a) := fun h => mistakenPractice (h conduct legal)

/-- II-II.152.2, s. c.. The contrary cites Paul’s statement that he gives counsel on this matter. What Paul commends falls outside wrongdoing under the distinct normative premise that wrongdoing cannot rightly be counseled. -/
theorem pauls_explicit_counsel_in_first_corinthians_excludes_intrinsic_wrongdoing_if_right_counsel_cannot_recommend_sin
    {A : Type}
    (rightlyCounseled wrong : A → Prop)
    (dedication : A)
    (paul : rightlyCounseled dedication)
    (principle : ∀ a, wrong a → ¬ rightlyCounseled a) :
    ¬ wrong dedication := fun h => principle dedication h paul

theorem a_community_can_cover_each_of_two_duties_even_when_no_individual_performs_both :
    (∀ duty : Bool, ∃ person : Bool, person = duty) ∧
    (∀ person : Bool, ¬ (∀ duty : Bool, person = duty)) := by
  constructor
  · exact fun duty => ⟨duty, rfl⟩
  · intro person h
    cases person with
    | false => exact Bool.noConfusion (h true)
    | true => exact Bool.noConfusion (h false)

/-- II-II.152.2, ad 2. Aquinas invokes magnanimity as Aristotle’s example of a quantitatively extreme act that observes the rational mean. The reason for dedication and the selected field of abstention likewise determine his evaluation. -/
theorem an_extreme_description_by_quantity_can_be_consonant_with_the_rational_mean_in_the_circumstances
    {A : Type}
    (maximumInQuantity fitsReason virtuousMean : A → Prop)
    (act : A)
    (quantity : maximumInQuantity act)
    (endOfAct : fitsReason act)
    (measure : ∀ a, fitsReason a → virtuousMean a) :
    maximumInQuantity act ∧ virtuousMean act := ⟨quantity,measure act endOfAct⟩

/-- II-II.152.2, ad 3. In the interpretation Aquinas attributes to Augustine, Plato accommodated the opinion of his fellow citizens. An outward action undertaken for that reason is insufficient evidence of personal endorsement of their judgment. -/
theorem platos_reported_compliance_with_a_custom_does_not_establish_his_private_moral_judgment
    {A : Type}
    (conformedToCustom assentedToMoralVerdict : A → Prop)
    (reportedAct : A)
    (circumstance : conformedToCustom reportedAct)
    (augustine : ¬ assentedToMoralVerdict reportedAct) :
    ¬ (∀ a, conformedToCustom a → assentedToMoralVerdict a) := fun h => augustine (h reportedAct circumstance)

end Aquinas.EnduringPurposeAndTheDistributionOfDutiesDisputed
