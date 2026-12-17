import Scholasticism.Aquinas.BaptismAsAppliedWashingAndItsInstitution

namespace Aquinas.TheKindOfWaterAndTheMeaningOfTheBaptismalForm

/-- III.66.4, arg. 1. The objection appeals to salt and earthy material in seawater, already admitted in the practice Aquinas is discussing. This rules out interpreting simplicity as absolute freedom from anything mixed with water. -/
theorem seawater_refutes_a_demand_to_exclude_every_admixture_from_baptismal_water
    {M : Type}
    (sea : M)
    (eligible hasAdmixture : M → Prop)
    (usage : eligible sea)
    (seawater : hasAdmixture sea) :
    ¬ (∀ x, eligible x → ¬ hasAdmixture x) := fun rule => rule _ usage seawater

/-- III.66.4, ad 1. Aquinas draws the required boundary at the loss of the species of water. The alteration of the sea falls within that boundary. A mixed instance can therefore be eligible according to his criterion. -/
theorem the_seawater_case_can_satisfy_the_requirement_of_kind_while_failing_a_stricter_standard_of_purity
    {M : Type}
    (sea : M)
    (pureByExclusion waterKind eligible : M → Prop)
    (instanceGiven : waterKind sea ∧ ¬ pureByExclusion sea)
    (criterion : ∀ x, eligible x ↔ waterKind x) :
    eligible sea ∧ ¬ (∀ x, eligible x → pureByExclusion x) := by
  have fits := (criterion sea).2 instanceGiven.1
  exact ⟨fits,fun rule => instanceGiven.2 (rule _ fits)⟩

/-- III.66.4, arg. 2. The received practice adds chrism in solemn baptism. A rule prohibiting any addition would therefore disqualify this accepted case. -/
theorem the_solemn_admixture_of_chrism_would_exclude_solemn_water_if_any_admixture_were_disqualifying
    {M : Type}
    (font : M)
    (added eligible : M → Prop)
    (custom : added font ∧ eligible font) :
    ¬ (∀ w, added w → ¬ eligible w) := fun rule => rule _ custom.1 custom.2

/-- III.66.4, ad 2. The chrism example is qualified by the case of a mixture in which another substance predominates. Aquinas then distinguishes mud from a liquid extracted from it. The whole and the separated part can fall on different sides of the same criterion. -/
theorem a_liquid_expressed_from_an_ineligible_mixture_may_itself_retain_the_kind_required_of_water
    {M : Type}
    (mud water : M)
    (waterKind eligible : M → Prop)
    (criterion : ∀ x, eligible x ↔ waterKind x)
    (predominance : ¬ waterKind mud)
    (separated : waterKind water) :
    ¬ eligible mud ∧ eligible water := ⟨Aquinas.Tertia.an_admixture_is_decisive_if_it_changes_the_kind_of_liquid M mud waterKind eligible criterion predominance,(criterion _).2 separated⟩

/-- III.66.4, arg. 3. The objector treats the water issuing from a mixed living body as itself a bodily mixture and invokes the theory that elements are not actual as such in a mixed body. The transfer from composition to the fluid issuing from it is a separate premise. -/
theorem the_objection_about_christs_side_transfers_a_claim_about_elements_in_a_body_to_what_issues_from_it
    {M : Type}
    (stream : M)
    (fromMixedBody itselfMixed pureWater : M → Prop)
    (origin : fromMixedBody stream)
    (transfer : ∀ x, fromMixedBody x → itselfMixed x)
    (elementTheory : ∀ x, itselfMixed x → ¬ pureWater x) :
    ¬ pureWater stream := elementTheory _ (transfer _ origin)

/-- III.66.4, ad 3. Aquinas understands John 19 as recording true water and blood, both issuing miraculously from a dead body. He interprets this in a polemic for the reality of Christ’s body. The conclusion below concerns his counterexample to the inference about the fluid’s kind. His appeal to four elements and four humors belongs to his historical physiology. -/
theorem the_miraculous_outflow_defeats_the_inference_from_origin_in_a_mixed_body_to_identity_as_a_humor
    {M : Type}
    (stream : M)
    (fromBody trueWater humor : M → Prop)
    (john : fromBody stream ∧ trueWater stream)
    (kinds : ∀ x, trueWater x → ¬ humor x) :
    ¬ (∀ x, fromBody x → humor x) := fun rule => kinds _ john.2 (rule _ john.1)

/-- III.66.4, arg. 4. The objection treats altered qualities as a reason to deny simplicity while comparing two liquids Aquinas accepts. These cases defeat a requirement that every sensible quality remain unaltered. -/
theorem the_lye_and_bath_cases_raise_the_question_whether_changed_sensible_qualities_require_a_changed_kind
    {M : Type}
    (bath : M)
    (eligible alteredInQuality : M → Prop)
    (caseGiven : eligible bath ∧ alteredInQuality bath) :
    ¬ (∀ x, eligible x → ¬ alteredInQuality x) := fun rule => rule _ caseGiven.1 caseGiven.2

/-- III.66.4, ad 4. Aquinas assimilates the cases in the objection because the water passes through other bodies and receives a quality. On the assumption that its kind persists, the material condition is met. The proof formalizes the medieval classification only. -/
theorem an_altered_quality_alone_does_not_entail_incorporation_into_a_different_substantial_kind
    {M : Type}
    (bath : M)
    (alteredInQuality waterKind eligible : M → Prop)
    (sample : alteredInQuality bath ∧ waterKind bath)
    (criterion : ∀ x, eligible x ↔ waterKind x) :
    eligible bath ∧ ¬ (∀ x, alteredInQuality x → ¬ waterKind x) := ⟨(criterion _).2 sample.2,fun rule => rule _ sample.1 sample.2⟩

/-- III.66.4, arg. 5. The objection compares rose water and rain under a shared description of their origin. One would infer equal eligibility from that description only with an additional rule transferring the kind or the eligibility. -/
theorem an_analogy_of_origin_with_rain_does_not_supply_the_kind_of_a_liquid_without_a_rule_of_transfer
    {M : Type}
    (rain rose : M)
    (risesAsVapor eligible : M → Prop)
    (likeness : risesAsVapor rain ∧ risesAsVapor rose)
    (rainGiven : eligible rain)
    (transfer : ∀ x y, risesAsVapor x → risesAsVapor y → eligible x → eligible y) :
    eligible rose := transfer _ _ likeness.1 likeness.2 rainGiven

/-- III.66.4, ad 5. Aquinas distinguishes their products. In his account rain has the kind water, while the rose liquid retains the properties of its source. The test uses his classification of the two products and does not assume that a common mode of production determines their kind. -/
theorem a_common_description_of_formation_can_leave_rain_and_a_plant_liquid_on_opposite_sides_of_the_material_condition
    {M : Type}
    (rain rose : M)
    (waterKind eligible : M → Prop)
    (rainGiven : waterKind rain)
    (plantLiquid : ¬ waterKind rose)
    (criterion : ∀ x, eligible x ↔ waterKind x) :
    eligible rain ∧ ¬ eligible rose := ⟨(criterion _).2 rainGiven,fun h => plantLiquid ((criterion _).1 h)⟩

/-- III.66.4, s. c.. The earlier article assigns water as the proper matter. The contrary argument makes belonging to the kind its necessary condition. This yields an exclusion independently of how a materially different fluid acquired its name. -/
theorem the_contrary_argument_requires_water_in_its_own_kind_and_therefore_excludes_a_liquid_which_is_water_only_by_name
    {M : Type}
    (sample : M)
    (waterKind eligible : M → Prop)
    (material : ∀ x, eligible x → waterKind x)
    (different : ¬ waterKind sample) :
    ¬ eligible sample := fun h => different (material _ h)

/-- III.66.5, arg. 1. John 1 identifies Christ as baptizer. The objection adds that an act should be ascribed to the principal agent, then questions both the minister’s self-ascription and the emphasis of the expressed pronoun. Exclusive agency is the additional premise the reply disputes. -/
theorem the_priority_of_the_principal_agent_excludes_the_ministers_self_ascription_only_if_an_act_cannot_be_ascribed_to_an_instrument
    {P : Type}
    (minister christ : P)
    (mayBeNamed : P → Prop)
    (distinct : minister ≠ christ)
    (exclusive : ∀ p, mayBeNamed p → p = christ) :
    ¬ mayBeNamed minister := fun h => distinct (exclusive _ h)

/-- III.66.5, ad 1. Aquinas accepts the Greek passive form and treats the explicit Latin pronoun as an emphasis on intention. His prior conclusion about signifying the act and its principal source explains how the Greek form can suffice. The theological difference between immediate instrument and principal power motivates the interpretation. -/
theorem the_greek_passive_can_express_the_ministerial_act_and_the_trinitarian_invocation_without_an_explicit_first_person_pronoun
    {F : Type}
    (greek : F)
    (expressesWashing invokesTrinity expressesBaptism saysI : F → Prop)
    (exercise : expressesWashing greek)
    (invocation : invokesTrinity greek)
    (specification : ∀ x, expressesWashing x → invokesTrinity x → expressesBaptism x)
    (passive : ¬ saysI greek) :
    expressesBaptism greek ∧ ¬ (∀ x, expressesBaptism x → saysI x) := by
  have validForm := Aquinas.Tertia.the_words_identify_both_the_instrumental_act_and_its_principal_source F greek expressesWashing invokesTrinity expressesBaptism exercise invocation specification
  exact ⟨validForm,fun rule => passive (rule _ validForm)⟩

/-- III.66.5, arg. 2. Matthew 28 enjoins teaching and baptizing. A teacher need not announce the act in a separate formula. To infer the same for baptism would require that sharing a commission settled this further requirement. -/
theorem the_analogy_with_teaching_requires_the_same_role_for_the_accompanying_words_in_teaching_and_in_baptism
    {A : Type}
    (teaching baptism : A)
    (commissioned requiresWordsNamingAct : A → Prop)
    (command : commissioned teaching ∧ commissioned baptism)
    (instruction : ¬ requiresWordsNamingAct teaching)
    (parity : ∀ x y, commissioned x → commissioned y → requiresWordsNamingAct x → requiresWordsNamingAct y) :
    ¬ requiresWordsNamingAct baptism := fun h => instruction (parity _ _ command.2 command.1 h)

/-- III.66.5, ad 2. Colossians 3 extends the invocation to deeds generally. Aquinas cites Alexander III on immersion with the invocation but with no words specifying the baptismal act. This is the reason the two accepted linguistic forms must both signify that act. -/
theorem trinitarian_invocation_is_consistent_with_an_unspecified_washing_and_therefore_cannot_alone_determine_its_sacramental_purpose
    {C : Type}
    (action : C)
    (invokes namesWashing valid : C → Prop)
    (alexander : invokes action ∧ ¬ namesWashing action)
    (essential : ∀ c, valid c → namesWashing c) :
    ¬ valid action ∧ ¬ (∀ c, invokes c → valid c) := by
  have omitted : ¬ valid action := fun h => alexander.2 (essential _ h)
  exact ⟨omitted,fun rule => omitted (rule _ alexander.1)⟩

/-- III.66.5, arg. 3. The objection gives a child or a deaf recipient and cites Sirach on speech without a hearing. It draws a conclusion about fit address only if understanding is required for the words to have their purpose. -/
theorem addressing_a_person_unable_to_hear_would_be_futile_if_the_sole_end_of_the_words_were_to_impart_understanding
    {P : Type}
    (child : P)
    (understands appropriateAddress : P → Prop)
    (recipient : ¬ understands child)
    (instructionOnly : ∀ p, appropriateAddress p → understands p) :
    ¬ appropriateAddress child := fun h => recipient (instructionOnly _ h)

/-- III.66.5, ad 3. For Aquinas sacramental words derive efficacy from the divine Word. Their address can thus have a purpose in addition to imparting understanding. His second example is a liturgical address to salt, an insensible thing. -/
theorem words_ordered_to_an_effect_can_be_addressed_fittingly_even_where_the_recipient_does_not_understand
    {P : Type}
    (recipient : P)
    (effectIntended understands purposeful : P → Prop)
    (caseGiven : effectIntended recipient ∧ ¬ understands recipient)
    (efficacy : ∀ p, effectIntended p → purposeful p) :
    purposeful recipient ∧ ¬ (∀ p, purposeful p → understands p) := by
  have purpose := efficacy _ caseGiven.1
  exact ⟨purpose,fun rule => caseGiven.2 (rule _ purpose)⟩

/-- III.66.5, arg. 4. The objection uses the numbers in Acts 2 and 4 to propose a plural subject as well as plural recipients. The cited multiplicity of persons establishes the proposed grammatical plurality of agents only with an additional distributive premise. -/
theorem the_baptism_of_a_multitude_does_not_fix_the_number_of_agents_acting_together_on_each_recipient
    {G : Type}
    (groupGiven : G)
    (manyRecipients jointAgentsForOne : G → Prop)
    (acts : manyRecipients groupGiven)
    (transition : ∀ g, manyRecipients g → jointAgentsForOne g) :
    jointAgentsForOne groupGiven := transition _ acts

/-- III.66.5, ad 4. Aquinas contrasts one minister addressing several recipients under necessity with proposed joint ministers. In his case one person can utter the words and the other can perform the outward act. The example rules out a single completed ministry assembled from those two partial acts. His separate argument against self-baptism distinguishes agent and recipient. -/
theorem a_division_of_washing_and_speaking_between_two_agents_does_not_supply_a_single_agent_performing_both
    {P : Type}
    (speaker washer : P)
    (saysWords washes completes : P → Prop)
    (speakerOnly : saysWords speaker ∧ ¬ washes speaker)
    (washerOnly : washes washer ∧ ¬ saysWords washer)
    (alone : ∀ p, completes p → saysWords p ∧ washes p) :
    (¬ completes speaker ∧ ¬ completes washer) ∧ (∃ p, saysWords p) ∧ (∃ p, washes p) := ⟨⟨fun h => speakerOnly.2 (alone _ h).2,fun h => washerOnly.2 (alone _ h).1⟩,⟨speaker,speakerOnly.1⟩,⟨washer,washerOnly.1⟩⟩

/-- III.66.5, arg. 5. The objection transfers the dependence of baptism on the Passion to an express naming requirement for the formula. The transfer would follow from a universal naming condition on every source of power. -/
theorem requiring_every_source_of_sacramental_power_to_be_explicitly_named_would_require_mention_of_the_passion
    {E : Type}
    (passion : E)
    (suppliesPower namedInForm : E → Prop)
    (efficacy : suppliesPower passion)
    (allSourcesNamed : ∀ x, suppliesPower x → namedInForm x) :
    namedInForm passion := allSourcesNamed _ efficacy

/-- III.66.5, ad 5. Aquinas orders three terms. The Passion ranks above the minister but remains instrumental relative to the Trinity. The ground for naming the principal belongs to the highest term of that order. Merely ranking above some instrument therefore does not pick out that term. -/
theorem the_passions_priority_to_the_minister_remains_compatible_with_its_instrumentality_relative_to_the_trinity
    {E : Type}
    (trinity passion minister : E)
    (superiorTo : E → E → Prop)
    (highest : E → Prop)
    (passionPower : superiorTo passion minister)
    (sourceGiven : superiorTo trinity passion)
    (criterion : ∀ x y, superiorTo x y → ¬ highest y) :
    superiorTo passion minister ∧ ¬ highest passion := ⟨passionPower,criterion _ _ sourceGiven⟩

/-- III.66.5, arg. 6. The objection counts three personal properties and understands the number of the invocation by that count. The move requires interpreting name exclusively at the level of distinct personal properties. -/
theorem the_plurality_of_personal_properties_would_call_for_a_plural_invocation_if_only_personal_properties_were_meant_by_name
    {F : Type}
    (trinitarian : F)
    (hasThreePersonalNames needsPlural : F → Prop)
    (persons : hasThreePersonalNames trinitarian)
    (countedAsPersons : ∀ f, hasThreePersonalNames f → needsPlural f) :
    needsPlural trinitarian := countedAsPersons _ persons

/-- III.66.5, ad 6. Lombard IV.3 distinguishes naming each person from altering the grammatical number of the invocation. Aquinas argues that the power at work belongs to the common essence and that the one essential name therefore stands in the singular. Both forms can name the three persons, so that condition alone does not preserve the form. -/
theorem lombards_contrast_of_singular_and_plural_invocation_preserves_the_distinction_between_three_personal_names_and_one_divine_power
    {F : Type}
    (singular plural : F)
    (threeNames oneInvocation preservesForm valid : F → Prop)
    (persons : threeNames singular ∧ threeNames plural)
    (number : oneInvocation singular ∧ ¬ oneInvocation plural)
    (formRule : ∀ x, threeNames x → (preservesForm x ↔ oneInvocation x))
    (essential : ∀ x, valid x → preservesForm x) :
    (preservesForm singular ∧ ¬ preservesForm plural) ∧ ¬ valid plural ∧ ¬ (∀ x, threeNames x → preservesForm x) := Lombard.the_singular_invocation_can_name_each_person_while_the_plural_departs_from_the_prescribed_form singular plural threeNames oneInvocation preservesForm valid persons number formRule essential

/-- III.66.5, arg. 7. Word and image can signify the Son, gift and love the Spirit. The objection infers interchangeability from reference. The reply distinguishes the public conventional use in the form from theological reference. -/
theorem other_names_would_be_interchangeable_in_the_form_if_naming_the_same_person_were_the_whole_criterion
    {N P : Type}
    (customary alternate : N)
    (denotes : N → P)
    (acceptable : N → Prop)
    (same : denotes customary = denotes alternate)
    (received : acceptable customary)
    (transfer : ∀ x y, denotes x = denotes y → acceptable x → acceptable y) :
    acceptable alternate := transfer _ _ same received

/-- III.66.5, ad 7. Aquinas compares the ordinary names of the persons in a language with the ordinary choice of water for washing. A title can designate the same person without satisfying the received usage. The particular naming claim remains a premise in this historical theological reconstruction. -/
theorem sharing_a_personal_referent_does_not_make_every_title_the_customary_name_in_the_baptismal_form
    {N P : Type}
    (customary alternate : N)
    (denotes : N → P)
    (received permissible : N → Prop)
    (same : denotes customary = denotes alternate)
    (custom : received customary ∧ ¬ received alternate)
    (ruleOfForm : ∀ n, permissible n → received n) :
    denotes customary = denotes alternate ∧ ¬ permissible alternate := ⟨same,fun h => custom.2 (ruleOfForm _ h)⟩

/-- III.66.5, s. c.. Matthew 28 provides the act of baptizing and the three personal names in a single commission. Aquinas’s reading takes those two features together as supporting the formulation. -/
theorem the_matthean_commission_supplies_both_the_act_and_the_three_personal_names_from_which_the_formula_is_read
    {F : Type}
    (commission : F)
    (specifiesAct namesPersons : F → Prop)
    (matthew : specifiesAct commission ∧ namesPersons commission) :
    ∃ f, specifiesAct f ∧ namesPersons f := ⟨commission,matthew⟩

end Aquinas.TheKindOfWaterAndTheMeaningOfTheBaptismalForm
