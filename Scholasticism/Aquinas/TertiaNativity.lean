import Scholasticism.Aquinas.TertiaConception

namespace Aquinas.Tertia

/-- ST III.35.1. Subject and terminus of birth. -/
theorem birth_has_a_personal_subject_and_a_natural_terminus
    (E F G : Type)
    (event : E)
    (infant : F)
    (humanity : G)
    (subjectOf : E → F)
    (terminusOf : E → G)
    (born : subjectOf event = infant)
    (natureReceived : terminusOf event = humanity)
    : ∃ e, subjectOf e = infant ∧ terminusOf e = humanity := ⟨event, born, natureReceived⟩

/-- ST III.35.2. Two births and one person. -/
theorem two_origins_can_have_one_and_the_same_personal_subject
    (E F : Type)
    (eternal temporal : E)
    (son : F)
    (subjectOf : E → F)
    (father : subjectOf eternal = son)
    (mother : subjectOf temporal = son)
    (distinctOrigins : eternal ≠ temporal)
    : subjectOf eternal = subjectOf temporal ∧ eternal ≠ temporal := ⟨father.trans mother.symm, distinctOrigins⟩

/-- ST III.35.3. Mary as the natural mother. -/
theorem actual_maternal_origin_excludes_the_model_of_mere_passage
    (E : Type)
    (mary christ : E)
    (originatesBodilyFrom passedThroughOnly motherOf : E → E → Prop)
    (origin : originatesBodilyFrom christ mary)
    (motherhood : ∀ x y, originatesBodilyFrom x y → motherOf y x)
    (mereChannel : ∀ x y, passedThroughOnly x y → ¬ originatesBodilyFrom x y)
    : motherOf mary christ ∧ ¬ passedThroughOnly christ mary := ⟨motherhood christ mary origin, fun h => mereChannel christ mary h origin⟩

/-- ST III.35.4. Why the title Mother of God follows. -/
theorem a_maternal_relation_transfers_across_identity_of_the_person_named
    (E : Type)
    (mary bornOfMary divineWord : E)
    (motherOf : E → E → Prop)
    (birth : motherOf mary bornOfMary)
    (personalUnion : bornOfMary = divineWord)
    : motherOf mary divineWord := personalUnion ▸ birth

/-- ST III.35.5. Real maternity and the temporal name of son. -/
theorem a_real_maternal_relation_supplies_the_temporal_relative_predication
    (E : Type)
    (mary christ : E)
    (realMaternity trulySonOf : E → E → Prop)
    (maternalRelation : realMaternity mary christ)
    (converseRelation : ∀ x y, realMaternity x y → trulySonOf y x)
    : trulySonOf christ mary := converseRelation mary christ maternalRelation

/-- ST III.35.6. The inference concerning pain at the Nativity. -/
theorem the_sources_explanation_of_labor_pain_is_conditional_on_a_bodily_change
    (E : Type)
    (birth : E)
    (bodilyOpening suffersOrdinaryBirthPain : E → Prop)
    (miracle : ¬ bodilyOpening birth)
    (attributedMechanism : ∀ x, suffersOrdinaryBirthPain x → bodilyOpening x)
    : ¬ suffersOrdinaryBirthPain birth := fun h => miracle (attributedMechanism birth h)

/-- ST III.35.7. Bethlehem and descent from David. -/
theorem the_davidic_city_provides_a_sign_of_the_promised_descendant
    (E F : Type)
    (christ david : E)
    (bethlehem : F)
    (birthplace : E → F)
    (descendant : E → E → Prop)
    (birth : birthplace christ = bethlehem)
    (city : birthplace david = bethlehem)
    (lineage : descendant christ david)
    : birthplace christ = birthplace david ∧ descendant christ david := ⟨birth.trans city.symm, lineage⟩

/-- ST III.35.8. The fitting time of birth. -/
theorem the_chosen_time_depends_on_the_sources_premise_of_divine_providence
    (E : Type)
    (birthTime : E)
    (divinelyChosen orderedWisely fitting : E → Prop)
    (choice : divinelyChosen birthTime)
    (providence : ∀ x, divinelyChosen x → orderedWisely x)
    (order : ∀ x, orderedWisely x → fitting x)
    : fitting birthTime := order birthTime (providence birthTime choice)

/-- ST III.36.1. Why recognition was selective. -/
theorem an_all_evident_manifestation_would_conflict_with_the_assumed_path_to_the_cross
    (E : Type)
    (birth : E)
    (universallyRecognized proceedsToCrucifixion : E → Prop)
    (passion : proceedsToCrucifixion birth)
    (counterfactual : ∀ x, universallyRecognized x → ¬ proceedsToCrucifixion x)
    : ¬ universallyRecognized birth := fun h => counterfactual birth h passion

/-- ST III.36.2. Chosen witnesses and mediated disclosure. -/
theorem disclosure_to_chosen_witnesses_can_reach_people_who_were_absent
    (E : Type)
    (sender witness hearer : E)
    (disclosesTo testifiesTo : E → E → Prop)
    (revelation : disclosesTo sender witness)
    (transmission : testifiesTo witness hearer)
    : ∃ x, disclosesTo sender x ∧ testifiesTo x hearer := ⟨witness, revelation, transmission⟩

/-- ST III.36.3. Representative witnesses and the reach of salvation. -/
theorem representatives_of_distinct_groups_can_foreshadow_a_universal_scope
    (E : Type)
    (shepherd magus : E)
    (israelite gentile witnessed : E → Prop)
    (first : israelite shepherd ∧ witnessed shepherd)
    (second : gentile magus ∧ witnessed magus)
    : (∃ x, israelite x ∧ witnessed x) ∧ (∃ x, gentile x ∧ witnessed x) := ⟨⟨shepherd, first⟩, ⟨magus, second⟩⟩

/-- ST III.36.4. An infant and the signs accompanying him. -/
theorem an_external_sign_can_disclose_power_while_the_infant_exhibits_weakness
    (E : Type)
    (infant sign : E)
    (ordinaryWeakness manifestsDivinePower : E → Prop)
    (humanity : ordinaryWeakness infant)
    (signification : manifestsDivinePower sign)
    (distinction : sign ≠ infant)
    : ordinaryWeakness infant ∧ (∃ x, x ≠ infant ∧ manifestsDivinePower x) := ⟨humanity, ⟨sign, distinction, signification⟩⟩

/-- ST III.36.5. Signs adapted to the knower. -/
theorem the_choice_of_sign_is_relative_to_the_recipient
    (E F : Type)
    (magus shepherd : E)
    (star angel : F)
    (familiar fittingFor : E → F → Prop)
    (astronomy : familiar magus star)
    (revelation : familiar shepherd angel)
    (pedagogy : ∀ x y, familiar x y → fittingFor x y)
    : fittingFor magus star ∧ fittingFor shepherd angel := ⟨pedagogy magus star astronomy, pedagogy shepherd angel revelation⟩

/-- ST III.36.6. The sequence of the manifestations. -/
theorem the_order_of_witnesses_also_orders_the_corresponding_significations
    (E : Type)
    (shepherds magi temple : E)
    (precedes : E → E → Prop)
    (first : precedes shepherds magi)
    (second : precedes magi temple)
    (transmission : ∀ x y z, precedes x y → precedes y z → precedes x z)
    : precedes shepherds temple := transmission shepherds magi temple first second

/-- ST III.36.7. The evidence concerning the star. -/
theorem a_sign_with_behavior_excluded_by_ordinary_stars_is_not_an_ordinary_star
    (E : Type)
    (star : E)
    (ordinaryStar guidesToOneHouse : E → Prop)
    (guidance : guidesToOneHouse star)
    (astronomicalPremise : ∀ x, ordinaryStar x → ¬ guidesToOneHouse x)
    : ¬ ordinaryStar star := fun h => astronomicalPremise star h guidance

/-- ST III.36.8. The homage of the Magi. -/
theorem the_magi_serve_as_a_figure_of_faith_across_distance
    (E : Type)
    (magi : E)
    (comesFromAfar worships typifiesGentileFaith : E → Prop)
    (journey : comesFromAfar magi)
    (homage : worships magi)
    (figurativeReading : ∀ x, comesFromAfar x → worships x → typifiesGentileFaith x)
    : typifiesGentileFaith magi := figurativeReading magi journey homage

/-- ST III.37.1. Circumcision and the burden of the Law. -/
theorem voluntary_observance_can_model_obedience_without_a_personal_need_for_remission
    (E : Type)
    (christ : E)
    (undergoesRite needsRemission exemplifiesObedience : E → Prop)
    (circumcision : undergoesRite christ)
    (sinlessness : ¬ needsRemission christ)
    (submission : ∀ x, undergoesRite x → exemplifiesObedience x)
    : exemplifiesObedience christ ∧ ¬ needsRemission christ := ⟨submission christ circumcision, sinlessness⟩

/-- ST III.37.2. The name Jesus. -/
theorem a_name_signifying_salvation_fits_the_office_it_names
    (E F : Type)
    (christ : E)
    (jesus : F)
    (saves : E → Prop)
    (signifiesSavior : F → Prop)
    (fittingName : F → E → Prop)
    (office : saves christ)
    (meaning : signifiesSavior jesus)
    (naming : ∀ n x, signifiesSavior n → saves x → fittingName n x)
    : fittingName jesus christ := naming jesus christ meaning office

/-- ST III.37.3. The firstborn and the offering. -/
theorem two_observances_can_coincide_at_one_presentation
    (E : Type)
    (templeVisit : E)
    (firstbornPresented offeringMade : E → Prop)
    (firstborn : firstbornPresented templeVisit)
    (sacrifice : offeringMade templeVisit)
    : ∃ x, firstbornPresented x ∧ offeringMade x := ⟨templeVisit, firstborn, sacrifice⟩

/-- ST III.37.4. Mary’s observance of purification. -/
theorem observance_as_an_example_does_not_imply_being_bound_by_a_purification_precept
    (E : Type)
    (mary : E)
    (fulfillsPurificationRule boundByPurificationRule : E → Prop)
    (observance : fulfillsPurificationRule mary)
    (exceptionalBirth : ¬ boundByPurificationRule mary)
    : ¬ (∀ x, fulfillsPurificationRule x → boundByPurificationRule x) := fun h => exceptionalBirth (h mary observance)

end Aquinas.Tertia
