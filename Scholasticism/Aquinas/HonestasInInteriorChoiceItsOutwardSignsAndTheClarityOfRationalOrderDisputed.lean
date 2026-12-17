import Scholasticism.Aquinas.TheAuthorityOfAWitnessAndTheConditionalShameOfTheVirtuousDisputed

namespace Aquinas.HonestasInInteriorChoiceItsOutwardSignsAndTheClarityOfRationalOrderDisputed

/-- II-II.145.1, arg. 1. The objection joins Cicero on what deserves to be sought for itself to Aristotle on happiness as the end of virtue. Excluding its own worth needs an additional premise. -/
theorem ordering_virtue_to_happiness_removes_its_own_worth_only_if_the_two_grounds_of_desire_are_exclusive
    {A : Type}
    (forHappiness forItself honorable : A → Prop)
    (virtue : A)
    (endOfVirtue : forHappiness virtue)
    (exclusivity : ∀ a, forHappiness a → ¬ forItself a)
    (cicero : ∀ a, honorable a → forItself a) :
    ¬ honorable virtue := fun h => exclusivity virtue endOfVirtue (cicero virtue h)

/-- II-II.145.1, arg. 2. The objection joins Isidore’s association of honestas with honor to Aristotle’s ascription of praise to virtue. A further object of honor challenges a universal identification when honor is taken in the same respect. -/
theorem an_object_honored_besides_virtue_defeats_a_universal_identification_of_honor_with_personal_virtue
    {A : Type}
    (honored personalVirtue : A → Prop)
    (object : A)
    (esteem : honored object)
    (other : ¬ personalVirtue object) :
    ¬ (∀ a, honored a → personalVirtue a) := fun h => other (h object esteem)

/-- II-II.145.1, arg. 3. The objector reads 1 Corinthians 14 as addressing exterior conduct while Aristotle locates virtue in choice. A visible sign can be distinct from the choice it expresses. -/
theorem pauls_admonition_about_outward_decency_can_concern_conduct_that_discloses_an_interior_choice
    {A : Type}
    (manifests : A → A → Prop)
    (conduct choice : A)
    (sign : manifests conduct choice)
    (different : conduct ≠ choice) :
    ¬ (∀ x y, manifests x y → x = y) := fun h => different (h conduct choice sign)

/-- II-II.145.1, arg. 4. The objection invokes the wealth sense of honestas in Sirach 11. The local abbreviated quotation mentions goods and evils, life and death. Article 3 gives the poverty and wealth wording explicitly. Applying the moral predicate needs a rule for sameness of sense. -/
theorem applying_a_scriptural_term_to_prosperity_yields_a_moral_characterization_only_on_a_univocal_reading
    {A : Type}
    (receivesName morallyWorthy : A → Prop)
    (wealth : A)
    (usage : receivesName wealth)
    (ruleOfSense : ∀ a, receivesName a → morallyWorthy a) :
    morallyWorthy wealth := ruleOfSense wealth usage

/-- II-II.145.1, s. c.. The contrary treats Cicero’s four principal kinds as exhausting the relevant divisions on both sides. The common membership criterion yields coextension. -/
theorem two_classes_with_the_same_exhaustive_division_by_cardinal_virtue_have_the_same_extension
    {A K : Type}
    (honorable virtuous : A → Prop)
    (belongs : A → K → Prop)
    (cicero : ∀ a, honorable a ↔ (∃ k, belongs a k))
    (ethics : ∀ a, virtuous a ↔ (∃ k, belongs a k)) :
    ∀ a, honorable a ↔ virtuous a := fun a => (cicero a).trans (ethics a).symm

/-- II-II.145.1, ad 1. Aquinas reserves exclusive finality for happiness. Virtue and knowledge have their own worth even as they lead to a more perfect good. -/
theorem something_desirable_in_its_own_right_can_also_lead_to_a_further_good
    {A : Type}
    (intrinsic servesFurtherEnd : A → Prop)
    (virtue : A)
    (worth : intrinsic virtue)
    (service : servesFurtherEnd virtue) :
    ¬ (∀ a, servesFurtherEnd a → ¬ intrinsic a) := fun h => h virtue service worth

/-- II-II.145.1, ad 2. Aquinas distinguishes higher objects of honor, God and happiness, from subordinate supports of virtue. For virtue itself worth grounds honor and service to a further end grounds praise. -/
theorem virtue_can_be_due_both_honor_for_its_excellence_and_praise_for_its_order_to_happiness
    {A : Type}
    (virtuous excellent meritsHonor servesEnd meritsPraise : A → Prop)
    (act : A)
    (good : virtuous act)
    (perfection : ∀ a, virtuous a → excellent a)
    (title : ∀ a, excellent a → meritsHonor a)
    (service : servesEnd act)
    (praise : ∀ a, servesEnd a → meritsPraise a) :
    meritsHonor act ∧ meritsPraise act := ⟨Aquinas.MoralBeautyAndHonor.virtue_can_be_called_honorable_through_the_excellence_it_realizes virtuous excellent meritsHonor act good perfection title,praise act service⟩

/-- II-II.145.1, ad 3. The reply recalls the earlier definition of honor as testimony to excellence. Human testimony calls for a sign. Outward conduct can supply that sign of a choice. -/
theorem external_conduct_supplies_a_sign_to_human_witnesses_of_the_rectitude_rooted_in_interior_choice
    {A : Type}
    (humanHonor needsManifestation needsSign : A → Prop)
    (manifestsChoice : A → A → Prop)
    (honor conduct choice : A)
    (publicAct : humanHonor honor)
    (testimony : ∀ a, humanHonor a → needsManifestation a)
    (expression : ∀ a, needsManifestation a → needsSign a)
    (witness : manifestsChoice conduct choice) :
    needsSign honor ∧ manifestsChoice conduct choice := ⟨Aquinas.HonorAndService.honor_intended_as_human_testimony_needs_an_outward_sign humanHonor needsManifestation needsSign honor publicAct testimony expression,witness⟩

/-- II-II.145.1, ad 4. The reply explains how people who esteem wealth can praise the prosperous with the same word. An individual bearing the designation and lacking virtue refutes an inference from usage alone. -/
theorem the_popular_transfer_of_the_name_to_prosperity_does_not_entail_that_the_prosperous_are_virtuous
    {P : Type}
    (wealthy receivesName virtuous : P → Prop)
    (person : P)
    (wealth : wealthy person)
    (usage : ∀ p, wealthy p → receivesName p)
    (limitation : ¬ virtuous person) :
    ¬ (∀ p, receivesName p → virtuous p) := fun h => limitation (h person (usage person wealth))

/-- II-II.145.2, arg. 1. The objector distinguishes beauty appearing to sight from the good sought through appetite. Distinct faculties can have the same object. -/
theorem apprehending_and_desiring_can_be_distinct_acts_terminating_in_the_same_good
    {F A : Type}
    (directedAt : F → A → Prop)
    (sight appetite : F)
    (good : A)
    (distinct : sight ≠ appetite)
    (seen : directedAt sight good)
    (desired : directedAt appetite good) :
    ∃ x y, x ≠ y ∧ (∃ a, directedAt x a ∧ directedAt y a) := ⟨sight,appetite,distinct,good,seen,desired⟩

/-- II-II.145.2, arg. 2. The objection links honor to honestas and glory to clarity. Distinct relations can be borne toward the very same object. -/
theorem distinct_relations_of_honor_and_glory_can_refer_to_one_excellence
    {R A : Type}
    (regards : R → A → Prop)
    (honor glory : R)
    (excellence : A)
    (distinct : honor ≠ glory)
    (honorific : regards honor excellence)
    (glorious : regards glory excellence) :
    ¬ (∀ x y a, regards x a → regards y a → x = y) := fun h => distinct (h honor glory excellence honorific glorious)

/-- II-II.145.2, arg. 3. Ezekiel 16 associates trust in bodily beauty with a disordered choice. The example challenges an unqualified conversion while leaving the sense of spiritual beauty open. -/
theorem ezekiels_warning_defeats_a_reading_that_makes_any_bodily_beauty_a_sufficient_condition_of_virtue
    {P : Type}
    (bodilyBeauty disordered virtuous : P → Prop)
    (person : P)
    (ezekiel : bodilyBeauty person ∧ disordered person)
    (contrary : ∀ p, disordered p → ¬ virtuous p) :
    ¬ (∀ p, bodilyBeauty p → virtuous p) := fun h => contrary person ezekiel.2 (h person ezekiel.1)

/-- II-II.145.2, s. c.. Aquinas’s contrary reads Paul’s uses of honestum in relation to bodily seemliness. The example establishes that the terms share an application in the passage. -/
theorem the_pauline_parallel_in_first_corinthians_twelve_supplies_a_shared_instance_of_honor_and_seemliness_in_speech
    {A : Type}
    (calledHonorable calledSeemly : A → Prop)
    (paulineCase : A)
    (language : calledHonorable paulineCase)
    (reading : calledSeemly paulineCase) :
    ∃ a, calledHonorable a ∧ calledSeemly a := ⟨paulineCase,language,reading⟩

/-- II-II.145.2, ad 1. Aquinas joins Dionysius on fittingness and beauty to the principle that the object moving appetite is the good as apprehended. His account of spiritual beauty supplies the intermediate conclusion. -/
theorem rational_order_and_clarity_can_move_desire_through_the_apprehension_of_the_fitting_as_good
    {A : Type}
    (ordered clear proportionate beautiful perceivedAsGood desirable : A → Prop)
    (act : A)
    (reason : ordered act)
    (clarity : clear act)
    (fitting : ∀ a, ordered a → clear a → proportionate a)
    (dionysius : ∀ a, proportionate a → beautiful a)
    (apprehension : ∀ a, beautiful a → perceivedAsGood a)
    (appetite : ∀ a, perceivedAsGood a → desirable a) :
    desirable act := appetite act (apprehension act (Aquinas.MoralBeautyAndHonor.rational_proportion_and_clarity_ground_the_analogy_of_spiritual_beauty ordered clear proportionate beautiful act reason clarity fitting dionysius))

/-- II-II.145.2, ad 2. The reply recalls glory as an effect of honoring or praising. The earlier account supplies the premise linking the public sign and the manifested excellence. -/
theorem honor_can_make_the_excellence_known_which_then_becomes_the_subject_of_glory
    {A : Type}
    (honorOrPraise manifests occasionsGlory : A → Prop)
    (recognition : A)
    (honor : honorOrPraise recognition)
    (witness : ∀ a, honorOrPraise a → manifests a)
    (glory : ∀ a, manifests a → occasionsGlory a) :
    occasionsGlory recognition := Aquinas.VaingloryAndManifestation.magnanimity_has_a_relation_to_glory_through_honor_and_praise honorOrPraise manifests occasionsGlory recognition honor witness glory

/-- II-II.145.2, ad 3. The reply distinguishes the bodily beauty in Ezekiel 16 and the warning in Ezekiel 28 about taking pride even in a spiritual excellence. The object of pride and the person’s response to it must be distinguished. -/
theorem a_good_quality_and_the_proud_response_it_occasions_can_have_opposed_moral_character
    {A : Type}
    (spirituallyGood prideful : A → Prop)
    (concerns : A → A → Prop)
    (beauty pride : A)
    (gift : spirituallyGood beauty)
    (misuse : prideful pride)
    (occasion : concerns pride beauty)
    (contrary : ∀ a, prideful a → ¬ spirituallyGood a) :
    concerns pride beauty ∧ pride ≠ beauty := ⟨occasion,fun h => contrary pride misuse (h ▸ gift)⟩

end Aquinas.HonestasInInteriorChoiceItsOutwardSignsAndTheClarityOfRationalOrderDisputed
