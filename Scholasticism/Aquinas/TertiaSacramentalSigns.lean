import Scholasticism.Aquinas.TertiaAscension

namespace Aquinas.Tertia

/-- ST III.60.1. Sacrament in the genus of sign. -/
theorem predication_by_relation_to_holiness_includes_a_specific_sign_relation
    (E : Type)
    (rite reality : E)
    (signifies orderedToHoly : E → E → Prop)
    (holy : E → Prop)
    (sign : signifies rite reality)
    (sacred : holy reality)
    (denomination : ∀ x y, signifies x y → holy y → orderedToHoly x y)
    : ∃ y, holy y ∧ orderedToHoly rite y := ⟨reality, sacred, denomination rite reality sign sacred⟩

/-- ST III.60.2. Specifying the formal object of the sign. -/
theorem the_object_of_a_sacramental_sign_is_holy_as_sanctifying
    (E F : Type)
    (rite : E)
    (effect : F)
    (signifies : E → F → Prop)
    (sanctifies holy : F → Prop)
    (meaning : signifies rite effect)
    (office : sanctifies effect)
    (holiness : ∀ x, sanctifies x → holy x)
    : ∃ x, signifies rite x ∧ holy x ∧ sanctifies x := ⟨effect, meaning, holiness effect office, office⟩

/-- ST III.60.3. Memory, present grace and future glory. -/
theorem one_sacrament_refers_to_cause_present_effect_and_final_end
    (E F : Type)
    (rite : E)
    (passion grace glory : F)
    (signifies : E → F → Prop)
    (memorial : signifies rite passion)
    (presentSign : signifies rite grace)
    (prognosis : signifies rite glory)
    : ∃ s, signifies s passion ∧ signifies s grace ∧ signifies s glory := ⟨rite, memorial, presentSign, prognosis⟩

/-- ST III.60.4. The sensible medium. -/
theorem instruction_suited_to_human_knowing_begins_with_a_sensible_sign
    (E : Type)
    (rite : E)
    (ordinaryHumanSign sensible conveysSpiritualGood : E → Prop)
    (accommodation : ordinaryHumanSign rite)
    (medium : ∀ x, ordinaryHumanSign x → sensible x)
    (object : conveysSpiritualGood rite)
    : sensible rite ∧ conveysSpiritualGood rite := ⟨medium rite accommodation, object⟩

/-- ST III.60.5. Determinate sensible things. -/
theorem institution_determines_the_material_of_a_sign_with_a_divinely_assigned_effect
    (E F : Type)
    (rite : E)
    (water : F)
    (institutedMatter properMatter : E → F → Prop)
    (institution : institutedMatter rite water)
    (determinacy : ∀ x y, institutedMatter x y → properMatter x y)
    : ∃ material, properMatter rite material := ⟨water, determinacy rite water institution⟩

/-- ST III.60.6. Water and the words that determine its signification. -/
theorem words_can_specify_one_of_several_possible_meanings_of_one_material_sign
    (E F : Type)
    (water : E)
    (cleansing cooling : F)
    (suggests specifies : E → F → Prop)
    (first : suggests water cleansing)
    (second : suggests water cooling)
    (spokenForm : specifies water cleansing)
    (distinction : cleansing ≠ cooling)
    : (∃ x y, suggests water x ∧ suggests water y ∧ x ≠ y) ∧ specifies water cleansing := ⟨⟨cleansing, cooling, first, second, distinction⟩, spokenForm⟩

/-- ST III.60.7. The determinacy of the form. -/
theorem if_words_determine_the_species_a_change_of_that_determination_changes_the_rite
    (E F : Type)
    (first second : E)
    (signification : E → F)
    (sameSacramentalSpecies : E → E → Prop)
    (meaningDiffers : signification first ≠ signification second)
    (formalCause : ∀ x y, sameSacramentalSpecies x y → signification x = signification y)
    : ¬ sameSacramentalSpecies first second := fun h => meaningDiffers (formalCause first second h)

/-- ST III.60.8. Variation of words and the substance of meaning. -/
theorem a_verbal_change_preserving_intended_meaning_differs_from_a_substantial_change
    (E : Type)
    (incidental substantial : E)
    (preservesMeaning aimsAtChurchRite validChange : E → Prop)
    (first : preservesMeaning incidental ∧ aimsAtChurchRite incidental)
    (second : ¬ preservesMeaning substantial)
    (adequate : ∀ x, preservesMeaning x → aimsAtChurchRite x → validChange x)
    (necessary : ∀ x, validChange x → preservesMeaning x)
    : validChange incidental ∧ ¬ validChange substantial := ⟨adequate incidental first.1 first.2, fun h => second (necessary substantial h)⟩

/-- ST III.61.1. The need for sacraments. -/
theorem a_sensible_remedy_can_address_both_human_cognition_and_habituation
    (E : Type)
    (sign : E)
    (accessibleThroughSenses directsBodilyPractice fitsHumanNeed : E → Prop)
    (sense : accessibleThroughSenses sign)
    (discipline : directsBodilyPractice sign)
    (fitness : ∀ x, accessibleThroughSenses x → directsBodilyPractice x → fitsHumanNeed x)
    : fitsHumanNeed sign := fitness sign sense discipline

/-- ST III.61.2. The state of innocence. -/
theorem an_orderly_state_without_an_injury_has_no_need_of_a_remedy_as_remedy
    (E : Type)
    (innocence : E)
    (injured needsHealingSacrament : E → Prop)
    (integrity : ¬ injured innocence)
    (remedy : ∀ x, needsHealingSacrament x → injured x)
    : ¬ needsHealingSacrament innocence := fun h => integrity (remedy innocence h)

/-- ST III.61.3. Signs before Christ. -/
theorem faith_in_a_future_savior_can_be_expressed_through_a_prospective_sign
    (E F : Type)
    (fathers : E)
    (promise : F)
    (trustsFuture signifiesFaithBy : E → F → Prop)
    (faith : trustsFuture fathers promise)
    (confession : ∀ x y, trustsFuture x y → signifiesFaithBy x y)
    : ∃ x, trustsFuture fathers x ∧ signifiesFaithBy fathers x := ⟨promise, faith, confession fathers promise faith⟩

/-- ST III.61.4. Sacraments of the New Law. -/
theorem prospective_and_retrospective_reference_distinguish_two_signs_of_one_event
    (E F : Type)
    (earlier later : E)
    (christEvent : F)
    (anticipates recalls : E → F → Prop)
    (oldLaw : anticipates earlier christEvent)
    (newLaw : recalls later christEvent)
    : ∃ x, anticipates earlier x ∧ recalls later x := ⟨christEvent, oldLaw, newLaw⟩

/-- ST III.62.2. What sacramental grace adds. -/
theorem a_sacrament_specific_help_can_add_a_determination_to_grace_in_common
    (E F : Type)
    (person : E)
    (sacramentalEnd : F)
    (hasGrace : E → Prop)
    (assistedToward : E → F → Prop)
    (grace : hasGrace person)
    (particularGift : assistedToward person sacramentalEnd)
    : ∃ x, hasGrace x ∧ assistedToward x sacramentalEnd := ⟨person, grace, particularGift⟩

/-- ST III.62.3. Different senses of containing grace. -/
theorem the_same_rite_can_contain_grace_as_sign_and_as_instrument
    (E F : Type)
    (rite : E)
    (grace : F)
    (signifies instrumentallyCauses : E → F → Prop)
    (sign : signifies rite grace)
    (efficacy : instrumentallyCauses rite grace)
    : ∃ x, signifies x grace ∧ instrumentallyCauses x grace := ⟨rite, sign, efficacy⟩

/-- ST III.62.4. Transient instrumental power. -/
theorem an_instrumental_power_can_be_exercised_without_being_a_permanent_natural_form
    (E : Type)
    (instrument : E)
    (movedByPrincipal actsInstrumentally permanentOwnForm : E → Prop)
    (motion : movedByPrincipal instrument)
    (efficacy : ∀ x, movedByPrincipal x → actsInstrumentally x)
    (transientPower : ¬ permanentOwnForm instrument)
    : actsInstrumentally instrument ∧ ¬ permanentOwnForm instrument := ⟨efficacy instrument motion, transientPower⟩

/-- ST III.62.5. Humanity, sacrament and the Passion. -/
theorem a_joined_instrument_mediates_action_on_a_separate_instrument
    (E : Type)
    (divinity humanity rite : E)
    (moves : E → E → Prop)
    (union : moves divinity humanity)
    (institution : moves humanity rite)
    : ∃ intermediary, moves divinity intermediary ∧ moves intermediary rite := ⟨humanity, union, institution⟩

/-- ST III.62.6. Faith in the Passion before the Passion. -/
theorem faith_can_reach_a_future_event_without_an_earlier_external_rite_being_its_instrument
    (E : Type)
    (oldRite : E)
    (signifiesFuturePassion instrumentalEffectFromPastPassion : E → Prop)
    (figure : signifiesFuturePassion oldRite)
    (chronology : ∀ x, signifiesFuturePassion x → ¬ instrumentalEffectFromPastPassion x)
    : ¬ instrumentalEffectFromPastPassion oldRite := chronology oldRite figure

/-- ST III.63.1. Character as designation. -/
theorem a_distinctive_mark_can_designate_a_person_for_divine_worship
    (E : Type)
    (believer : E)
    (publiclyMarked appointedToCult : E → Prop)
    (character : publiclyMarked believer)
    (designation : ∀ x, publiclyMarked x → appointedToCult x)
    : ∃ x, publiclyMarked x ∧ appointedToCult x := ⟨believer, character, designation believer character⟩

/-- ST III.63.2. Character as a power. -/
theorem receiving_and_giving_in_worship_are_two_uses_of_a_spiritual_power
    (E : Type)
    (recipient minister : E)
    (canReceive canConfer spiritualPower : E → Prop)
    (reception : canReceive recipient)
    (ministry : canConfer minister)
    (power : ∀ x, canReceive x ∨ canConfer x → spiritualPower x)
    : spiritualPower recipient ∧ spiritualPower minister := ⟨power recipient (Or.inl reception), power minister (Or.inr ministry)⟩

/-- ST III.63.3. Whose character it is. -/
theorem participation_in_christian_worship_points_to_the_priesthood_of_its_head
    (E : Type)
    (believer : E)
    (hasCharacter deputedToChristianCult participatesInChristsPriesthood : E → Prop)
    (mark : hasCharacter believer)
    (designation : ∀ x, hasCharacter x → deputedToChristianCult x)
    (headship : ∀ x, deputedToChristianCult x → participatesInChristsPriesthood x)
    : participatesInChristsPriesthood believer := headship believer (designation believer mark)

/-- ST III.63.4. The immediate subject of character. -/
theorem an_operative_designation_belongs_to_the_power_from_which_the_act_proceeds
    (E F : Type)
    (character : E)
    (faculty : F)
    (ordersToOperation : E → Prop)
    (subjectForOperativeMark : F → Prop)
    (seatedIn : E → F → Prop)
    (operation : ordersToOperation character)
    (capacity : subjectForOperativeMark faculty)
    (ontology : ∀ x f, ordersToOperation x → subjectForOperativeMark f → seatedIn x f)
    : seatedIn character faculty := ontology character faculty operation capacity

/-- ST III.63.5. The persistence of a character. -/
theorem a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility
    (E : Type)
    (mark : E)
    (derivesFromEternalPriesthood subjectPersists indelible : E → Prop)
    (priesthood : derivesFromEternalPriesthood mark)
    (intellect : subjectPersists mark)
    (permanence : ∀ x, derivesFromEternalPriesthood x → subjectPersists x → indelible x)
    : indelible mark := permanence mark priesthood intellect

/-- ST III.63.6. The sacraments which imprint character. -/
theorem the_three_sacramental_designations_are_distinguished_by_their_offices
    (E : Type)
    (baptism confirmation orders : E)
    (deputesForWorship imprints : E → Prop)
    (entry : deputesForWorship baptism)
    (strength : deputesForWorship confirmation)
    (ministry : deputesForWorship orders)
    (mark : ∀ x, deputesForWorship x → imprints x)
    : imprints baptism ∧ imprints confirmation ∧ imprints orders := ⟨mark baptism entry, mark confirmation strength, mark orders ministry⟩

end Aquinas.Tertia
