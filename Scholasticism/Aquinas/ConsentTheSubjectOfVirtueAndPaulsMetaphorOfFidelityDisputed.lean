import Scholasticism.Aquinas.TheGoodDeprivedAndTheDegreesOfResponsibilityForAnAntecedentChoiceDisputed

namespace Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed

/-- II-II.151.1, arg. 1. The objection moves from something a person does with the body to a conclusion about where the virtue resides. To exclude the soul as subject requires the extra premise that the bodily matter fixes the subject of the habit. -/
theorem a_bodily_matter_excludes_a_disposition_of_the_soul_only_if_matter_and_subject_are_identified
    {V : Type}
    (bodilyMatter inSoul : V → Prop)
    (chastity : V)
    (matter : bodilyMatter chastity)
    (inference : ∀ v, bodilyMatter v → ¬ inSoul v) :
    ¬ inSoul chastity := inference chastity matter

/-- II-II.151.1, arg. 2. The objection presupposes that an aggressor can take chastity from the person harmed. The earlier teaching on coercion explains why imposing an event on a conscious person against their will yields an involuntary occurrence for that person. The objection confuses the agents. -/
theorem being_subject_to_anothers_force_cannot_itself_constitute_voluntary_consent
    {A : Type}
    (forced goesAgainstInclination knows againstWill involuntary : A → Prop)
    (imposedEvent : A)
    (externalForce : ∀ a, forced a → goesAgainstInclination a)
    (cognition : ∀ a, knows a → goesAgainstInclination a → againstWill a)
    (control : ∀ a, againstWill a → involuntary a)
    (imposition : forced imposedEvent)
    (awareness : knows imposedEvent) :
    involuntary imposedEvent := Aquinas.MoralVoluntary.violence_and_involuntariness forced goesAgainstInclination knows againstWill involuntary imposedEvent externalForce cognition control imposition awareness

/-- II-II.151.1, arg. 3. The objection challenges an unqualified declaration about virtue and unbelief. The prior treatment of charity permits the good of a particular act while distinguishing its further ordering to the due ultimate end. -/
theorem the_instance_of_chaste_conduct_in_a_person_without_faith_requires_a_distinction_between_particular_good_and_perfect_virtue
    {A : Type}
    (particularGood orderedToEnd complete : A → Prop)
    (act : A)
    (genuine : particularGood act)
    (limited : ¬ orderedToEnd act)
    (perfection : ∀ a, complete a → orderedToEnd a) :
    particularGood act ∧ ¬ complete act := Aquinas.CharityAsFriendship.a_genuine_particular_good_can_fall_short_of_perfection particularGood orderedToEnd complete act genuine limited perfection

/-- II-II.151.1, arg. 4. The objection reasons from Paul’s use of fruit to exclusion from virtues. The move assumes that fruit predicated by delight in an act is incompatible with virtue predicated by rational order. -/
theorem galatians_fives_classification_as_fruit_excludes_virtue_only_if_the_two_respects_cannot_be_present_in_one_case
    {A : Type}
    (fruit virtuousAct : A → Prop)
    (chosenAct : A)
    (galatians : fruit chosenAct)
    (exclusive : ∀ a, fruit a → ¬ virtuousAct a) :
    ¬ virtuousAct chosenAct := exclusive chosenAct galatians

/-- II-II.151.1, s. c.. The contrary appeals to Augustine’s criticism of expecting virtue of one’s wife while abandoning it oneself. The basis of classification is the rational ordering of desire in the agent, a criterion independently applicable to either spouse. -/
theorem the_call_in_augustines_admonition_applies_the_rational_measure_of_desire_to_the_husbands_conduct
    {A : Type}
    (measuresDesire preservesReason virtuous : A → Prop)
    (act : A)
    (moderation : measuresDesire act)
    (reason : ∀ a, measuresDesire a → preservesReason a)
    (virtue : ∀ a, preservesReason a → virtuous a) :
    virtuous act := Aquinas.ChastityAndSignification.chastity_is_classified_by_its_ordering_of_desire measuresDesire preservesReason virtuous act moderation reason virtue

/-- II-II.151.1, ad 1. Aquinas assigns the rational judgment and the will’s choice to the agent while giving the virtue a bodily matter. Two relations to the same disposition need not have the same second term. -/
theorem a_disposition_can_have_the_soul_as_subject_and_bodily_conduct_as_its_matter
    {V X : Type}
    (subject matter : V → X)
    (chastity : V)
    (soul body : X)
    (location : subject chastity = soul)
    (material : matter chastity = body)
    (difference : soul ≠ body) :
    subject chastity ≠ matter chastity := fun h => difference (location.symm.trans (h.trans material))

/-- II-II.151.1, ad 2. Augustine’s reply preserves the victim’s chastity where the disposition of the will endures. The perpetrator’s act can be bodily present without the person harmed choosing it. The proof depends on lack of consent and the premise that the person’s own contrary choice would be needed for such a loss. -/
theorem an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act
    {P A : Type}
    (inflictedOn consentedTo losesChastityBy : A → P → Prop)
    (assault : A)
    (person : P)
    (imposed : inflictedOn assault person)
    (noConsent : ¬ consentedTo assault person)
    (moralSubject : ∀ a p, losesChastityBy a p → consentedTo a p) :
    inflictedOn assault person ∧ ¬ losesChastityBy assault person := ⟨imposed,fun h => noConsent (moralSubject assault person h)⟩

/-- II-II.151.1, ad 3. Aquinas quotes Augustine’s distinction of acts and ends. His conclusion concerning virtue in its full sense assumes the due ordering to the final end. The inference leaves the particular description of a good action intact. -/
theorem augustines_requirement_of_faith_for_fully_right_ordering_does_not_erase_the_distinction_of_outward_act_and_end
    {A : Type}
    (rightInPart orderedToDueEnd completeVirtue : A → Prop)
    (act : A)
    (outward : rightInPart act)
    (lacksEnd : ¬ orderedToDueEnd act)
    (augustine : ∀ a, completeVirtue a → orderedToDueEnd a) :
    rightInPart act ∧ ¬ completeVirtue act := Aquinas.CharityAsFriendship.a_genuine_particular_good_can_fall_short_of_perfection rightInPart orderedToDueEnd completeVirtue act outward lacksEnd augustine

/-- II-II.151.1, ad 4. The reply attributes virtue according to right reason and fruit according to the delight of the fitting action. The earlier theory of spiritual fruit derives the fruit classification from its operation, perfection and delight. -/
theorem the_same_rationally_ordered_act_can_also_be_a_fruit_through_delight_in_its_perfection
    {A : Type}
    (producedBySpirit fitting delightful completed fruit rationallyOrdered : A → Prop)
    (act : A)
    (virtue : rationallyOrdered act)
    (work : producedBySpirit act ∧ fitting act ∧ completed act)
    (delight : ∀ a, fitting a → delightful a)
    (account : ∀ a, producedBySpirit a → completed a → delightful a → fruit a) :
    rationallyOrdered act ∧ fruit act := ⟨virtue,Aquinas.MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle producedBySpirit fitting delightful completed fruit act work delight account⟩

/-- II-II.151.2, arg. 1. The objector cites Augustine on not subordinating higher goods to lower ones. Read through ordered attachment of the mind, this principle can apply across virtues. -/
theorem augustines_ordered_movement_of_the_mind_applies_generally_if_chastity_is_meant_of_spiritual_fidelity
    {A : Type}
    (virtuous ordersHigherAboveLower spirituallyChaste : A → Prop)
    (order : ∀ a, virtuous a → ordersHigherAboveLower a)
    (augustine : ∀ a, ordersHigherAboveLower a → spirituallyChaste a) :
    ∀ a, virtuous a → spirituallyChaste a := fun a h => augustine a (order a h)

/-- II-II.151.2, arg. 2. The objection generalizes from rational regulation of appetitive activity in every virtue. That common property is insufficient to establish identity with the strict subject matter unless the name is taken univocally. -/
theorem the_etymology_of_chastity_from_chastening_excludes_a_special_matter_only_if_every_instance_of_regulation_has_that_name_properly
    {A : Type}
    (rationallyRegulates strictlyChaste : A → Prop)
    (other : A)
    (moderation : rationallyRegulates other)
    (differentMatter : ¬ strictlyChaste other) :
    ¬ (∀ a, rationallyRegulates a → strictlyChaste a) := fun h => differentMatter (h other moderation)

/-- II-II.151.2, arg. 3. The objection invokes a psalm concerning those who turn away from God. Under the specified spiritual sense its application can range beyond the literal bodily kind. -/
theorem the_psalmists_figurative_language_of_infidelity_can_include_departures_from_god_outside_the_proper_bodily_matter
    {A : Type}
    (turnsFromGod calledSpirituallyUnfaithful bodilyMatter : A → Prop)
    (choice : A)
    (departure : turnsFromGod choice)
    (metaphor : ∀ a, turnsFromGod a → calledSpirituallyUnfaithful a)
    (distinct : ¬ bodilyMatter choice) :
    ∃ a, calledSpirituallyUnfaithful a ∧ ¬ bodilyMatter a := ⟨choice,metaphor choice departure,distinct⟩

theorem the_proper_chastity_classified_by_macrobius_is_a_species_of_temperance_in_the_preceding_division : Aquinas.PartsOfTemperance.relation .chastity = .species ∧ Aquinas.PartsOfTemperance.relation .chastity ≠ .allied := by decide

/-- II-II.151.2, ad 1. The reply assigns the objection to the metaphorical sense. The earlier reading of 2 Corinthians 11 supplies an instance of faithful attachment to God outside the proper bodily matter. -/
theorem augustines_spiritual_chastity_is_illustrated_by_pauls_image_of_fidelity_to_christ
    {A : Type}
    (attached spiritualChastity bodilyMatter : A → Prop)
    (faith : A)
    (fidelity : attached faith)
    (paul : ∀ a, attached a → spiritualChastity a)
    (spiritual : ¬ bodilyMatter faith) :
    ∃ a, spiritualChastity a ∧ ¬ bodilyMatter a := Aquinas.ChastityAndSignification.the_spiritual_use_of_chastity_extends_beyond_its_proper_bodily_matter attached spiritualChastity bodilyMatter faith fidelity paul spiritual

/-- II-II.151.2, ad 2. Aquinas recalls the analogy of childhood in question 142 and extends the argument about growing appetite to attraction concerning preservation. Regulation names many acts but under this comparison has a special application. -/
theorem aquinass_analogy_of_an_appetite_that_grows_through_indulgence_explains_his_specific_use_of_a_general_word_for_regulation
    {A : Type}
    (indulged strengthened needsDirection : A → Prop)
    (appetite : A)
    (caseOfGrowth : indulged appetite)
    (habituation : ∀ a, indulged a → strengthened a)
    (direction : ∀ a, strengthened a → needsDirection a) :
    needsDirection appetite := Aquinas.FailuresOfTemperance.unchecked_desire_can_grow_by_being_indulged indulged strengthened needsDirection appetite caseOfGrowth habituation direction

/-- II-II.151.2, ad 3. The reply locates the contrary relation at the same figurative level on both sides. A choice of a disordered attachment can thereby count against spiritual fidelity even where the literal bodily matter is absent. -/
theorem departure_from_spiritual_fidelity_explains_the_opposition_in_the_psalmists_metaphorical_sense
    {A : Type}
    (disordersAttachment faithfulToGod bodilyMatter : A → Prop)
    (act : A)
    (departure : disordersAttachment act)
    (opposition : ∀ a, disordersAttachment a → ¬ faithfulToGod a)
    (scope : ¬ bodilyMatter act) :
    ¬ faithfulToGod act ∧ ¬ bodilyMatter act := ⟨opposition act departure,scope⟩

end Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed
