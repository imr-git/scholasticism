import Scholasticism.Aquinas.EndsOfOfferingAndMeasuresOfReligiousPraiseDisputed

namespace Aquinas.BodilySignsAndDedicationToDivineServiceDisputed

/-- II-II.81.7, arg. 1. John 4 requires worship in spirit and in truth. The objector assumes that an act cannot serve such worship unless it is itself an internal act. -/
theorem excluding_every_bodily_act_requires_reading_johns_spiritual_requirement_as_exhaustive
    {A : Type}
    (bodily internalAct servesWorship : A → Prop)
    (gesture : A)
    (externalAct : bodily gesture)
    (distinction : ∀ a, bodily a → ¬ internalAct a)
    (exclusiveReading : ∀ a, servesWorship a → internalAct a) :
    ¬ servesWorship gesture := fun h => distinction gesture externalAct (exclusiveReading gesture h)

/-- II-II.81.7, arg. 2. The objector supposes that outward gifts signify creaturely need and that treating God as needy is irreverent. Its inference applies to that supposition. -/
theorem the_objection_about_inferior_creatures_turns_on_what_the_outward_offering_signifies
    {A : Type}
    (impliesCreaturelyNeed fittingHonor : A → Prop)
    (offering : A)
    (interpretationOfGift : impliesCreaturelyNeed offering)
    (reverence : ∀ a, impliesCreaturelyNeed a → ¬ fittingHonor a) :
    ¬ fittingHonor offering := reverence offering interpretationOfGift

/-- II-II.81.7, arg. 3. The objection cites Augustine’s approval of Seneca’s criticism of gestures treating immortals as mortals. Extending this critique to every bodily act requires every bodily act to have that meaning. -/
theorem the_appeal_to_seneca_requires_applying_his_criticism_of_specific_offerings_to_all_bodily_signs
    {A : Type}
    (bodily attributesMortalNeed openToCritique : A → Prop)
    (extension : ∀ a, bodily a → attributesMortalNeed a)
    (seneca : ∀ a, attributesMortalNeed a → openToCritique a) :
    ∀ a, bodily a → openToCritique a := fun a h => seneca a (extension a h)

/-- II-II.81.7, s. c.. In the cited psalm both heart and flesh rejoice in the living God. Aquinas reads the flesh as grounding outward participation in that address. -/
theorem the_psalms_mention_of_heart_and_flesh_supplies_two_dimensions_of_one_address
    {A : Type}
    (heartRejoices fleshRejoices inwardParticipation outwardParticipation : A → Prop)
    (address : A)
    (heart : heartRejoices address)
    (flesh : fleshRejoices address)
    (inward : ∀ a, heartRejoices a → inwardParticipation a)
    (outward : ∀ a, fleshRejoices a → outwardParticipation a) :
    inwardParticipation address ∧ outwardParticipation address := ⟨inward address heart, outward address flesh⟩

/-- II-II.81.7, ad 1. The reply restricts Christ’s words to what is principal in worship. A subordinate sign can serve that principal worship without itself being principal. -/
theorem reading_john_as_identifying_the_principal_act_leaves_room_for_a_sign_that_serves_that_act
    {A : Type}
    (principalAct internalAct servesWorship : A → Prop)
    (sign : A)
    (john : ∀ a, principalAct a → internalAct a)
    (bodilySign : ¬ internalAct sign)
    (ministry : servesWorship sign) :
    servesWorship sign ∧ ¬ principalAct sign := ⟨ministry, fun h => bodilySign (john sign h)⟩

/-- II-II.81.7, ad 2. Aquinas joins the psalm denying divine need for food to Augustine’s account of visible sacrifice as a sacred sign of invisible sacrifice. -/
theorem a_visible_sacrifice_can_refer_to_an_interior_act_without_ascribing_material_need_to_god
    {A : Type}
    (signifies : A → A → Prop)
    (acceptedInteriorAct answersMaterialNeed : A → Prop)
    (visible inward : A)
    (augustine : signifies visible inward)
    (interior : acceptedInteriorAct inward)
    (psalm : ¬ answersMaterialNeed visible) :
    (∃ a, signifies visible a ∧ acceptedInteriorAct a) ∧ ¬ answersMaterialNeed visible := ⟨⟨inward, augustine, interior⟩, psalm⟩

/-- II-II.81.7, ad 3. The reply takes the criticism to target offerings treated as pleasing to the idol in themselves. That reading supplies no general objection to a sign used to awaken inward reverence. -/
theorem a_sign_evoking_spiritual_attention_is_distinguishable_from_a_gift_treated_as_pleasing_in_itself
    {A : Type}
    (bodily signOfInteriorAct offeredAsPleasingInItself : A → Prop)
    (sign : A)
    (material : bodily sign)
    (significance : signOfInteriorAct sign)
    (motive : ¬ offeredAsPleasingInItself sign) :
    (∃ a, bodily a ∧ signOfInteriorAct a) ∧ ¬ (∀ a, bodily a → offeredAsPleasingInItself a) := ⟨⟨sign, material, significance⟩, fun h => motive (h sign material)⟩

/-- II-II.81.8, arg. 1. Andronicus is cited on sanctity’s broad scope. Inferring a distinct virtue from that scope requires ruling out its possession by a virtue special in essence. -/
theorem the_objection_from_generality_needs_general_command_and_special_essence_to_be_incompatible
    {V : Type}
    (generalInScope : V → Prop)
    (sanctity religion : V)
    (andronicus : generalInScope sanctity)
    (exclusion : ¬ generalInScope religion) :
    sanctity ≠ religion := fun h => exclusion (h ▸ andronicus)

/-- II-II.81.8, arg. 2. The objection associates Dionysius’s account of immaculate purity with temperance’s exclusion of bodily disorder. The identification requires a rule assigning any purity to temperance alone. -/
theorem the_argument_from_purity_to_temperance_needs_all_purity_to_be_classified_by_its_bodily_object
    {A : Type}
    (pure ascribedToTemperance belongsToJustice : A → Prop)
    (sanctity : A)
    (dionysius : pure sanctity)
    (extension : ∀ a, pure a → ascribedToTemperance a)
    (exclusivity : ∀ a, ascribedToTemperance a → ¬ belongsToJustice a) :
    ¬ belongsToJustice sanctity := exclusivity sanctity (extension sanctity dionysius)

/-- II-II.81.8, arg. 3. The objection treats separate entries in one enumeration of justice’s parts as real distinctions. The inference needs the enumeration to give distinct realities to distinct entries. -/
theorem the_distinct_entries_for_sanctity_and_religion_imply_distinct_realities_only_under_an_injective_classification
    {N V : Type}
    (namedVirtue : N → V)
    (holinessName religionName : N)
    (entries : holinessName ≠ religionName)
    (individuation : ∀ n m, namedVirtue n = namedVirtue m → n = m) :
    namedVirtue holinessName ≠ namedVirtue religionName := fun h => entries (individuation holinessName religionName h)

/-- II-II.81.8, s. c.. The contrary cites Luke 1 on serving in holiness and justice. It supplies a shared instance under the descriptions of sanctity and religion. -/
theorem luke_places_divine_service_and_holiness_together_in_the_same_work
    {A : Type}
    (inHoliness servesGod religiousService : A → Prop)
    (work : A)
    (luke : inHoliness work ∧ servesGod work)
    (religion : ∀ a, servesGod a → religiousService a) :
    ∃ a, inHoliness a ∧ religiousService a := ⟨work, luke.1, religion work luke.2⟩

/-- II-II.81.8, ad 1. The reply compares sanctity with legal justice. In both analogies a virtue can direct a work beyond its own immediate acts to a common end. -/
theorem a_command_with_general_scope_can_direct_an_act_having_the_immediate_object_of_another_virtue
    {A : Type}
    (otherVirtuousWork directedToDivineGood properCulticAct : A → Prop)
    (work : A)
    (properObject : otherVirtuousWork work)
    (direction : directedToDivineGood work)
    (anotherKind : ¬ properCulticAct work) :
    ∃ a, otherVirtuousWork a ∧ directedToDivineGood a ∧ ¬ properCulticAct a := Aquinas.ReligionAsVirtue.sanctity_can_refer_works_of_other_virtues_to_divine_service otherVirtuousWork directedToDivineGood properCulticAct work properObject direction anotherKind

/-- II-II.81.8, ad 2. The reply cites Augustine on consecrated virginity. If dedication to God is required for the specified holiness, purity alone cannot establish it for an undedicated case. -/
theorem the_purity_temperance_produces_can_be_considered_apart_from_the_dedication_specifying_sanctity
    {A : Type}
    (pure dedicatedToGod sanctifiedUnderThisAspect : A → Prop)
    (undedicated : A)
    (temperance : pure undedicated)
    (lacking : ¬ dedicatedToGod undedicated)
    (orientation : ∀ a, sanctifiedUnderThisAspect a → dedicatedToGod a) :
    pure undedicated ∧ ¬ sanctifiedUnderThisAspect undedicated := ⟨temperance, fun h => lacking (orientation undedicated h)⟩

/-- II-II.81.8, ad 3. Aquinas distinguishes sanctity and religion in account while affirming their identity in reality. Two descriptions of the same virtue defeat the proposed inference from different entries. -/
theorem a_distinction_of_descriptions_in_a_list_can_preserve_identity_of_the_underlying_virtue
    {N V : Type}
    (underlyingVirtue : N → V)
    (holinessName religionName : N)
    (disposition : V)
    (words : holinessName ≠ religionName)
    (first : underlyingVirtue holinessName = disposition)
    (second : underlyingVirtue religionName = disposition) :
    holinessName ≠ religionName ∧ underlyingVirtue holinessName = underlyingVirtue religionName := ⟨words, first.trans second.symm⟩

end Aquinas.BodilySignsAndDedicationToDivineServiceDisputed
