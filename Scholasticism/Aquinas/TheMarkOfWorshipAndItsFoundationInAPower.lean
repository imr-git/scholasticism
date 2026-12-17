import Scholasticism.Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers

namespace Aquinas.TheMarkOfWorshipAndItsFoundationInAPower

/-- III.63.1, arg. 1. The objection reads the seal of 2 Timothy 2:19 as predestination in God. On that reading nobody needs an added quality merely for God to know whose they are. An exclusion of a second distinction for ecclesial acts requires an additional identification. -/
theorem the_divine_knowledge_of_those_who_are_his_supplies_an_extrinsic_distinction_without_a_mark_in_the_recipient
    {P : Type}
    (disciple : P)
    (eternallyKnown requiresMarkForKnowledge : P → Prop)
    (scripture : eternallyKnown disciple)
    (divineAct : ∀ p, eternallyKnown p → ¬ requiresMarkForKnowledge p) :
    ¬ requiresMarkForKnowledge disciple := divineAct _ scripture

/-- III.63.1, ad 1. The reply distinguishes designation to glory from appointment to acts of the present Church. Assigning each its end gives a reason for declining to identify the two designations, even in one subject. -/
theorem the_object_of_predestination_and_the_object_of_sacramental_appointment_can_be_distinguished_by_their_ends
    {D E : Type}
    (predestination character : D)
    (glory worship : E)
    (directs : D → E)
    (futureEnd : directs predestination = glory)
    (presentEnd : directs character = worship)
    (ends : glory ≠ worship) :
    predestination ≠ character := fun same => ends (futureEnd.symm.trans ((congrArg directs same).trans presentEnd))

/-- III.63.1, arg. 2. The objection takes Augustine’s description in De doctrina christiana II of something presenting an appearance to sense. Since an inward quality does not present such an appearance by itself, it cannot meet that unqualified sensory test. -/
theorem the_sensible_definition_of_a_sign_would_exclude_an_inward_quality_from_that_specific_mode_of_signifying
    {E : Type}
    (inward : E)
    (presentsAppearance sensibleSign : E → Prop)
    (hidden : ¬ presentsAppearance inward)
    (definitionOfSign : ∀ x, sensibleSign x → presentsAppearance x) :
    ¬ sensibleSign inward := fun h => hidden (definitionOfSign _ h)

/-- III.63.1, ad 2. Aquinas distinguishes seeing the exterior sign from knowing through that sign that someone has received baptismal character. Hebrews 1:3 supports a further extension of seal language by likeness. -/
theorem a_sensible_washing_can_make_an_inward_character_knowable_without_that_character_becoming_visible
    {P : Type}
    (disciple : P)
    (witnessedWashing knowsMarked directlySeesMark : P → Prop)
    (outward : witnessedWashing disciple)
    (sign : ∀ p, witnessedWashing p → knowsMarked p)
    (hidden : ¬ directlySeesMark disciple) :
    knowsMarked disciple ∧ ¬ (∀ p, knowsMarked p → directlySeesMark p) := ⟨sign _ outward,fun all => hidden (all _ (sign _ outward))⟩

/-- III.63.1, arg. 3. The objection cites Hebrews 9 on the earlier observances. Equal ability to mark a distinction between groups would transfer absence of character only under a rule that makes this common function determine every relevant effect. -/
theorem the_common_function_of_distinguishing_a_people_would_transfer_absence_of_character_only_if_that_function_fixed_the_mode
    {R : Type}
    (old newRite : R)
    (distinguishes imprints : R → Prop)
    (publicSigns : distinguishes old ∧ distinguishes newRite)
    (former : ¬ imprints old)
    (sameMode : ∀ x y, distinguishes x → distinguishes y → (imprints x ↔ imprints y)) :
    ¬ imprints newRite := fun h => former ((sameMode _ _ publicSigns.1 publicSigns.2).mpr h)

/-- III.63.1, ad 3. Aquinas expressly recalls III.62.6. There the earlier profession had a future object, excluding a retrospective exterior instrumental relation. Romans 4:11 calls the visible mark a seal. Its name thus does not settle which instrumental effects it has. -/
theorem an_earlier_bodily_seal_can_profess_faith_without_the_instrumental_efficacy_assigned_to_the_later_rite
    {R : Type}
    (old : R)
    (anticipates derivesFromAccomplished professes bodilySeal : R → Prop)
    (figure : anticipates old)
    (chronology : ∀ r, anticipates r → ¬ derivesFromAccomplished r)
    (faith : ∀ r, anticipates r → professes r)
    (romans : bodilySeal old) :
    bodilySeal old ∧ professes old ∧ ¬ derivesFromAccomplished old := ⟨romans,Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers.the_future_passion_can_be_present_to_faith_before_an_exterior_instrument_can_draw_on_its_accomplishment old anticipates derivesFromAccomplished professes figure chronology faith⟩

/-- III.63.1, s. c.. In 2 Corinthians 1:21–22 God seals and gives the pledge of the Spirit in the heart. The inference depends on reading this signation as a ground for an inward mark, distinct from recording an external membership. -/
theorem pauls_anointing_sealing_and_pledge_locate_the_signation_in_the_believer
    {P : Type}
    (recipient : P)
    (sealedByGod givenPledge inwardSignation : P → Prop)
    (paul : sealedByGod recipient ∧ givenPledge recipient)
    (reading : ∀ p, sealedByGod p → givenPledge p → inwardSignation p) :
    ∃ p, givenPledge p ∧ inwardSignation p := ⟨recipient,paul.2,reading _ paul.1 paul.2⟩

/-- III.63.2, arg. 1. The Greek character in Hebrews 1:3 is rendered figura. The objection takes the term in the technical sense of a figure bounded by quantity and accordingly assigns it to the fourth species, excluding the second. -/
theorem a_bodily_figure_classified_in_the_fourth_species_of_quality_would_be_excluded_from_the_second
    {E : Type}
    (mark : E)
    (bodilyFigure fourth second : E → Prop)
    (literal : bodilyFigure mark)
    (category : ∀ x, bodilyFigure x → fourth x)
    (disjoint : ∀ x, fourth x → ¬ second x) :
    ¬ second mark := disjoint _ (category _ literal)

/-- III.63.2, ad 1. To enter the genus by figure in the proper sense a thing requires bounded quantity. The reply grants the metaphorical term and denies the quantitative condition. Both judgments can therefore apply at once. -/
theorem metaphorical_configuration_cannot_supply_the_quantity_required_for_the_fourth_species_of_quality
    {E : Type}
    (mark : E)
    (figurative bounded fourth : E → Prop)
    (likeness : figurative mark)
    (spiritual : ¬ bounded mark)
    (properFigure : ∀ x, fourth x → bounded x) :
    figurative mark ∧ ¬ fourth mark := ⟨likeness,fun h => spiritual (properFigure _ h)⟩

/-- III.63.2, arg. 2. The objection treats the light by which Dionysius describes participation in divine beatitude as a sensible quality, then assigns it to the third species. The reply denies the literal reading. -/
theorem a_literal_classification_of_dionysian_light_as_sensible_light_would_place_it_in_the_third_species
    {E : Type}
    (mark : E)
    (sensibleLight third second : E → Prop)
    (illumination : sensibleLight mark)
    (classRule : ∀ x, sensibleLight x → third x)
    (exclusion : ∀ x, third x → ¬ second x) :
    ¬ second mark := exclusion _ (classRule _ illumination)

/-- III.63.2, ad 2. Aquinas restricts the third species in the objection to sensible passions or qualities. The Dionysian likeness of light can stand even though the mark fails that condition. -/
theorem the_spiritual_light_of_participation_fails_the_sensibility_condition_for_the_third_species_of_quality
    {E : Type}
    (mark : E)
    (illuminated sensible third : E → Prop)
    (dionysius : illuminated mark)
    (hidden : ¬ sensible mark)
    (genusRule : ∀ x, third x → sensible x) :
    illuminated mark ∧ ¬ third mark := ⟨dionysius,fun h => hidden (genusRule _ h)⟩

/-- III.63.2, arg. 3. An anonymous definition invokes ecclesial communion and sacred ordination. Taking a sign as relational does not yet locate its foundation. The objection adds the assumption that the sign relation exhausts what character is. -/
theorem defining_character_by_a_sign_implies_pure_relation_only_if_the_predication_determines_its_entire_category
    {E : Type}
    (mark : E)
    (sign whollyRelative spiritualPower : E → Prop)
    (definitionGiven : sign mark)
    (reduction : ∀ e, sign e → whollyRelative e)
    (exclusion : ∀ e, whollyRelative e → ¬ spiritualPower e) :
    ¬ spiritualPower mark := exclusion _ (reduction _ definitionGiven)

/-- III.63.2, ad 3. The relation signified by the term sign requires a foundation. An unmarked soul supplies a counterexample to grounding that relation immediately and universally in the nature of the soul. An additional foundation is required on the proposed division. -/
theorem a_relation_grounded_in_the_souls_essence_alone_would_be_common_to_every_soul
    {P : Type}
    (unmarked : P)
    (foundationalEssence addedFoundation : Prop)
    (bearsCharacter : P → Prop)
    (unmarkedSoul : ¬ bearsCharacter unmarked)
    (natural : foundationalEssence → ∀ p, bearsCharacter p)
    (alternatives : foundationalEssence ∨ addedFoundation) :
    ¬ foundationalEssence ∧ addedFoundation := by
  have excluded : ¬ foundationalEssence := fun h => unmarkedSoul (natural h unmarked)
  exact ⟨excluded,alternatives.elim (fun h => (excluded h).elim) id⟩

/-- III.63.2, arg. 4. The fourth objection takes an effect-like sign and a power that is a principle. The exclusion follows on the additional assumption that what is an effect in the first relation cannot act as a principle in a second. -/
theorem opposing_cause_and_effect_under_one_unchanging_respect_produces_the_objection_to_a_sign_being_a_principle
    {E : Type}
    (mark : E)
    (received principle : E → Prop)
    (sealImpressed : received mark)
    (exclusive : ∀ e, received e → ¬ principle e) :
    ¬ principle mark := exclusive _ sealImpressed

/-- III.63.2, ad 4. Aquinas compares the mark backward with the sensible sacrament that impresses it and forward with the recipient’s authorized operation. Joining the two relations distinguishes derivative origin from incapacity for subsequent action. -/
theorem an_impressed_character_can_be_an_effect_of_the_exterior_rite_and_a_principle_of_a_later_act
    {E : Type}
    (rite mark worship : E)
    (impresses disposes : E → E → Prop)
    (impression : impresses rite mark)
    (operation : disposes mark worship) :
    (∃ x, impresses rite x ∧ disposes x worship) ∧ ¬ (∀ x, impresses rite x → ¬ disposes x worship) := ⟨⟨mark,impression,operation⟩,fun all => all _ impression operation⟩

/-- III.63.2, s. c.. Aristotle gives passion, power and habit as three terms. Aquinas appeals to permanence against passion and the capacity for good or bad use against a habit of virtue or vice. This leaves a power within the proposed division. -/
theorem persistence_and_susceptibility_to_good_and_bad_use_eliminate_passion_and_moral_habit_from_the_threefold_division
    {E : Type}
    (mark : E)
    (passion power habit passesQuickly permitsBoth : E → Prop)
    (division : passion mark ∨ power mark ∨ habit mark)
    (lasting : ¬ passesQuickly mark)
    (changing : ∀ x, passion x → passesQuickly x)
    (moralUse : permitsBoth mark)
    (determination : ∀ x, habit x → ¬ permitsBoth x) :
    power mark := division.elim (fun h => (lasting (changing _ h)).elim) (fun rest => rest.elim id (fun h => (determination _ h moralUse).elim))

/-- III.63.2, co.. The determination expressly employs III.62.4’s distinction concerning what is referred to a category by its complete term. The new application concerns ministerial character as a power for receiving or dispensing. The permanence of the character in its subject is addressed separately in article 5. -/
theorem instrumental_reduction_to_the_category_of_power_does_not_require_direct_membership_in_the_same_category
    {E G : Type}
    (mark : E)
    (powerKind : G)
    (referred properlyIn : E → G → Prop)
    (ministerial : referred mark powerKind)
    (derivative : ¬ properlyIn mark powerKind) :
    ¬ (∀ x g, referred x g → properlyIn x g) := Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers.the_reduction_of_alteration_to_quality_distinguishes_referred_membership_from_proper_membership_in_a_genus mark powerKind referred properlyIn ministerial derivative

/-- III.63.3, arg. 1. The objection cites Ephesians 4:30. To exclude the designation as Christ’s it must read the two attributions as mutually exclusive under every respect. -/
theorem the_spirits_sealing_in_ephesians_does_not_by_itself_exclude_an_attribution_to_the_son
    {E : Type}
    (mark : E)
    (attributedSpirit attributedChrist : E → Prop)
    (paul : attributedSpirit mark)
    (exclusive : ∀ x, attributedSpirit x → ¬ attributedChrist x) :
    ¬ attributedChrist mark := exclusive _ paul

/-- III.63.3, ad 1. Aquinas understands the Pauline sealing here by the end of glory. A gift freely given comes from love and is thereby appropriated to the Spirit. The appropriation applies a relation to the gift under this description. -/
theorem a_gift_attributed_to_the_spirit_as_love_can_have_the_common_divine_giver_and_be_ordered_to_glory
    {E : Type}
    (grace : E)
    (divineGift originatesInLove appropriatedSpirit ordersToGlory : E → Prop)
    (gift : divineGift grace ∧ ordersToGlory grace)
    (freely : ∀ x, divineGift x → originatesInLove x)
    (spirit : ∀ x, originatesInLove x → appropriatedSpirit x) :
    (divineGift grace ∧ appropriatedSpirit grace) ∧ ordersToGlory grace := ⟨⟨gift.1,spirit _ (freely _ gift.1)⟩,gift.2⟩

/-- III.63.3, arg. 2. The objection attributes the infusion of grace to the whole Trinity. If every special attribution of the character could only follow the attribution of grace, it would rule out special reference to Christ’s priestly authority. -/
theorem the_common_trinitarian_source_of_grace_would_control_every_attribution_of_the_mark_if_its_referent_exhausted_its_relations
    {E : Type}
    (mark : E)
    (signifiesCommonGrace specialAttribution : E → Prop)
    (gift : signifiesCommonGrace mark)
    (exclusive : ∀ x, signifiesCommonGrace x → ¬ specialAttribution x) :
    ¬ specialAttribution mark := exclusive _ gift

/-- III.63.3, ad 2. The mark is itself a reality relative to the exterior sacrament and a sign relative to the final gift. As designation for Christian worship, the mark relates the believer to the priesthood from which that worship derives. This second relation survives the objection from the common source of grace. -/
theorem the_authority_of_christian_worship_and_the_grace_signified_support_two_relations_of_one_sacramental_character
    {P : Type}
    (believer : P)
    (hasCharacter deputed participates signifiesGrace : P → Prop)
    (mark : hasCharacter believer)
    (designation : ∀ p, hasCharacter p → deputed p)
    (authority : ∀ p, deputed p → participates p)
    (gift : signifiesGrace believer) :
    signifiesGrace believer ∧ participates believer := ⟨gift,Aquinas.Tertia.participation_in_christian_worship_points_to_the_priesthood_of_its_head P believer hasCharacter deputed participates mark designation authority⟩

/-- III.63.3, arg. 3. The objector cites De Trinitate XV on charity and the apocalyptic mark of the beast. If the sole distinction relevant to the problem were the one that separates by final end, a mark of present cult would have to coincide with it. -/
theorem augustines_distinction_of_the_children_of_the_kingdom_concerns_the_end_for_which_charity_is_decisive
    {P : Type}
    (distinguishedByPresentMark destinedKingdom hasCharity : P → Prop)
    (augustine : ∀ p, destinedKingdom p → hasCharity p)
    (identification : ∀ p, distinguishedByPresentMark p → destinedKingdom p) :
    ∀ p, distinguishedByPresentMark p → hasCharity p := fun p h => augustine p (identification p h)

/-- III.63.3, ad 3. Aquinas reads the apocalyptic mark by obstinate malice or by profession of illicit worship. The same distinction of ends allows a person with the sacramental designation to lack the charity ordered to eternal life. -/
theorem the_ends_of_present_profession_and_final_life_admit_different_distinguishing_criteria
    {P : Type}
    (person : P)
    (marked possessesCharity ordersToWorship : P → Prop)
    (office : marked person)
    (absence : ¬ possessesCharity person)
    (criterion : ∀ p, marked p → ordersToWorship p) :
    ordersToWorship person ∧ ¬ (∀ p, marked p → possessesCharity p) := ⟨criterion _ office,fun universal => absence (universal _ office)⟩

/-- III.63.3, s. c.. The counterauthority quotes an anonymous definition in which the eternal character imprints the rational soul. Hebrews 1:3 supplies its Christological identification. Substitution transfers the imprinting relation in the definition to Christ. -/
theorem the_eternal_character_named_by_the_definition_can_be_identified_through_the_title_in_hebrews
    {E : Type}
    (eternalCharacter christ soul : E)
    (imprints : E → E → Prop)
    (definitionGiven : imprints eternalCharacter soul)
    (hebrews : eternalCharacter = christ) :
    imprints christ soul := hebrews ▸ definitionGiven

end Aquinas.TheMarkOfWorshipAndItsFoundationInAPower
