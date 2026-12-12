import Scholasticism.Aquinas.OneEndAndTheFulfillmentOfPreceptAndPromise

namespace Aquinas.WhatTheSeedContainsAndHowLoveBearsTheYoke

/-- I-II.107.3, arg. 1. The objection turns on points of faith stated in the Gospel. Its use of a missing earlier article requires a criterion of express statement. -/
theorem one_newly_articulated_article_excludes_containment_only_if_every_contained_article_was_already_articulated
    {A : Type}
    (point : A)
    (gospel expresslyEarlier : A → Prop)
    (contained : Prop)
    (later : gospel point)
    (missing : ¬ expresslyEarlier point)
    (criterion : contained → (∀ a, gospel a → expresslyEarlier a)) :
    ¬ contained := fun h => missing (criterion h point later)

/-- I-II.107.3, ad 1. Aquinas’s universal assertion of correspondence between Gospel beliefs and earlier figures is a premise of his typological reading. The model derives coverage from witnesses for the articles. -/
theorem a_corresponding_figure_can_cover_the_later_confession_without_repeating_its_explicit_formulation
    {A F : Type}
    (point : A)
    (gospel explicitEarlier : A → Prop)
    (figureOf : F → A → Prop)
    (articulated : gospel point)
    (correspondence : ∀ a, gospel a → (∃ f, figureOf f a))
    (newWording : ¬ explicitEarlier point) :
    (∃ f, figureOf f point) ∧ ¬ (∀ a, (∃ f, figureOf f a) → explicitEarlier a) := by
  have image := correspondence point articulated
  exact ⟨image,fun all => newWording (all point image)⟩

/-- I-II.107.3, arg. 2. The gloss on Matthew 5:19 orders the sayings as greater and lesser. The argument presupposes the kind of inclusion in which the container cannot be exceeded. -/
theorem the_gloss_on_greater_gospel_commands_undermines_containment_only_under_a_size_bound_on_the_mode_of_containing
    {C : Type}
    (greater lesser : C)
    (exceeds inside : C → C → Prop)
    (ranking : exceeds greater lesser)
    (capacity : ∀ c d, inside c d → ¬ exceeds c d) :
    ¬ inside greater lesser := fun h => capacity greater lesser h ranking

/-- I-II.107.3, ad 2. Against Faustus XIX.23 and 28 distinguishes external injury and the intention to injure. Aquinas separately distinguishes the substance of the command from the degree of manifestation. -/
theorem explicitly_forbidding_a_wrongful_movement_against_a_brother_expands_disclosure_even_when_its_substance_was_already_in_the_command
    {A : Type}
    (movement : A)
    (harmsInIntention underProhibition earlierExplicit laterExplicit : A → Prop)
    (caseOfAnger : harmsInIntention movement)
    (moralKind : ∀ a, harmsInIntention a → underProhibition a)
    (exposition : ∀ a, harmsInIntention a → laterExplicit a)
    (limitedHearing : ¬ earlierExplicit movement) :
    (underProhibition movement ∧ laterExplicit movement ∧ ¬ earlierExplicit movement) ∧ ¬ (∀ a, underProhibition a → earlierExplicit a) := by
  have prior := moralKind movement caseOfAnger
  exact ⟨⟨prior,exposition movement caseOfAnger,limitedHearing⟩,fun all => limitedHearing (all movement prior)⟩

/-- I-II.107.3, arg. 3. Aquinas distinguishes potential from fully present possession. The third objection assumes that acquiring the container is sufficient for possessing the later gift. -/
theorem the_claim_that_a_second_giving_was_superfluous_assumes_simultaneous_possession_of_everything_contained
    {P : Type}
    (holder : P)
    (hasOld hasNew needsFurther : P → Prop)
    (possession : hasOld holder)
    (simultaneous : ∀ p, hasOld p → hasNew p)
    (redundancy : ∀ p, hasNew p → ¬ needsFurther p) :
    ¬ needsFurther holder := redundancy holder (simultaneous holder possession)

/-- I-II.107.3, ad 3. The reply treats making the implicit explicit as a purpose of the further promulgation. It does not claim all former believers were ignorant of every article. -/
theorem a_figure_alone_can_leave_its_interpreter_in_need_of_the_explanation_provided_by_a_later_disclosure
    {P A : Type}
    (reader : P)
    (doctrine : A)
    (hasFigure knowsExplicit needsInterpretation : P → A → Prop)
    (figure : hasFigure reader doctrine)
    (obscurity : ¬ knowsExplicit reader doctrine)
    (explanation : ∀ p a, hasFigure p a → ¬ knowsExplicit p a → needsInterpretation p a) :
    needsInterpretation reader doctrine ∧ ¬ (∀ p a, hasFigure p a → knowsExplicit p a) := ⟨explanation reader doctrine figure obscurity,fun all => obscurity (all reader doctrine figure)⟩

/-- I-II.107.3, s. c.. Gregory, Homilies on Ezekiel I.6.12 and 15, illustrates the wheel in the wheel with Isaac carrying the wood. The correspondence between this earlier act and Christ bearing the cross is an exegetical premise. -/
theorem gregorys_isaac_and_the_cross_supply_an_instance_of_meaning_hidden_under_an_earlier_narrative
    {N E : Type}
    (isaac : N)
    (cross : E)
    (earlier : N → Prop)
    (discloses : E → Prop)
    (figures : N → E → Prop)
    (genesis : earlier isaac)
    (interpretation : figures isaac cross)
    (gospel : discloses cross) :
    ∃ n e, earlier n ∧ figures n e ∧ discloses e := ⟨isaac,cross,genesis,interpretation,gospel⟩

/-- I-II.107.3, co.. Mark 4:28 supplies the temporal stages. The inference uses the earlier distinction between virtual containment and actual presence. The Leonine text reads in incompleto under apparatus beta, with in completo in Pa. -/
theorem the_ear_can_prepare_the_full_grain_before_the_grain_is_present_and_its_ripeness_can_then_be_manifest
    {S : Type}
    (ear ripe : S)
    (prepares containsVirtually grainPresent : S → Prop)
    (seed : prepares ear)
    (potentiality : ∀ s, prepares s → containsVirtually s)
    (unfinished : ¬ grainPresent ear)
    (harvest : grainPresent ripe) :
    (containsVirtually ear ∧ ¬ grainPresent ear) ∧ grainPresent ripe ∧ ear ≠ ripe := by
  have initial := Aquinas.MoralLawFulfillment.virtual_containment_differs_from_actual_presence prepares containsVirtually grainPresent ear seed potentiality unfinished
  exact ⟨initial,harvest,fun h => initial.2 (h ▸ harvest)⟩

/-- I-II.107.3, co.. The Greek catena and Aquinas’s Catena retain more stages and readings than the Summa quotes. Comparison of two mappings of one Gospel image does not assert identity of the realities signified. -/
theorem a_staged_reading_of_mark_and_a_reading_about_the_growth_of_virtue_can_use_the_same_grain_without_equating_moses_and_personal_habituation
    {I R : Type}
    (ear : I)
    (moses perseverance : R)
    (historic moral : I → R)
    (readings : historic ear = moses ∧ moral ear = perseverance)
    (respects : moses ≠ perseverance) :
    historic ear ≠ moral ear ∧ historic ≠ moral := by
  have difference : historic ear ≠ moral ear := fun same => respects (readings.1.symm.trans (same.trans readings.2))
  exact ⟨difference,fun h => difference (congrFun h ear)⟩

/-- I-II.107.4, arg. 1. The Opus imperfectum on Matthew places the two commands side by side. The example supplies a person satisfying the outward prohibition while failing the inward one. -/
theorem the_prohibition_of_deliberate_anger_may_be_harder_than_abstaining_from_the_outward_deed_for_one_who_still_desires_it
    {P : Type}
    (learner : P)
    (abstainsFromDeed restrainsAnger : P → Prop)
    (externalAct : abstainsFromDeed learner)
    (inward : ¬ restrainsAnger learner) :
    (abstainsFromDeed learner ∧ ¬ restrainsAnger learner) ∧ ¬ (∀ p, abstainsFromDeed p → restrainsAnger p) := ⟨⟨externalAct,inward⟩,fun all => inward (all learner externalAct)⟩

/-- I-II.107.4, ad 1. The reply retains the Opus imperfectum’s narrower conclusion. Distinct orderings measure interior difficulty and the outward obligations. -/
theorem greater_difficulty_in_governing_motive_alone_does_not_establish_a_greater_number_of_material_requirements
    {L : Type}
    (gospel earlier : L)
    (harderWithin fewerWithout : L → L → Prop)
    (comparison : harderWithin gospel earlier)
    (ceremonies : fewerWithout gospel earlier)
    (asymmetry : ∀ x y, fewerWithout x y → ¬ fewerWithout y x) :
    harderWithin gospel earlier ∧ ¬ (∀ x y, harderWithin x y → fewerWithout y x) := ⟨comparison,fun all => asymmetry gospel earlier ceremonies (all gospel earlier comparison)⟩

/-- I-II.107.4, arg. 2. Deuteronomy 28 offers temporal goods, whereas Paul recounts a minister’s endurance. The objector treats the historical accompaniment as a legislated burden. -/
theorem the_hardships_in_second_corinthians_six_make_the_law_itself_more_burdensome_only_if_they_are_charged_to_it
    {A : Type}
    (affliction : A)
    (accompanies imposedByLaw onerous : A → Prop)
    (paul : accompanies affliction ∧ onerous affliction)
    (incidence : ∀ a, accompanies a → imposedByLaw a) :
    ∃ a, imposedByLaw a ∧ onerous a := ⟨affliction,incidence affliction paul.1,paul.2⟩

/-- I-II.107.4, ad 2. Aquinas distinguishes an affliction suffered in the life of a disciple from a legal obligation. Augustine Sermon 70 illustrates how desire for an end affects the burden felt. -/
theorem adversity_may_be_endured_out_of_love_without_being_imposed_as_a_precept_of_the_gospel
    {A : Type}
    (affliction : A)
    (encountered imposed borneForLove bearable : A → Prop)
    (caseOfTrial : encountered affliction ∧ ¬ imposed affliction)
    (endurance : borneForLove affliction)
    (affection : ∀ a, borneForLove a → bearable a) :
    (encountered affliction ∧ bearable affliction ∧ ¬ imposed affliction) ∧ ¬ (∀ a, encountered a → imposed a) := ⟨⟨caseOfTrial.1,affection affliction endurance,caseOfTrial.2⟩,fun all => caseOfTrial.2 (all affliction caseOfTrial.1)⟩

/-- I-II.107.4, arg. 3. The objector compares the two oath and separation rules. The argument needs more than a count of the words or provisions. -/
theorem an_addition_of_a_safeguard_would_mean_greater_difficulty_only_on_a_rule_assigning_a_higher_cost_to_every_addition
    {L : Type}
    (gospel earlier : L)
    (addsSafeguard harder : L → L → Prop)
    (examples : addsSafeguard gospel earlier)
    (monotonicity : ∀ x y, addsSafeguard x y → harder x y) :
    harder gospel earlier := monotonicity gospel earlier examples

/-- I-II.107.4, ad 3. Aquinas refers to Augustine’s reading of the prohibitions about divorce and swearing. The conclusion concerns keeping the underlying old precept. -/
theorem an_added_safeguard_can_reduce_occasions_of_perjury_and_ease_observance_of_the_prior_command
    {A : Type}
    (practice : A)
    (avoidsNeedlessOath avoidsOccasion safeguardsPrecept easesObservance : A → Prop)
    (avoidance : avoidsNeedlessOath practice)
    (occasion : ∀ x, avoidsNeedlessOath x → avoidsOccasion x)
    (protection : ∀ x, avoidsOccasion x → safeguardsPrecept x)
    (efficacy : ∀ x, safeguardsPrecept x → easesObservance x) :
    safeguardsPrecept practice ∧ easesObservance practice := by
  have p := Aquinas.MoralLawFulfillment.a_protective_counsel_can_fulfill_an_earlier_precept avoidsNeedlessOath avoidsOccasion safeguardsPrecept practice avoidance occasion protection
  exact ⟨p,efficacy practice p⟩

/-- I-II.107.4, s. c.. Hilary reads the labor under the earlier law and the burden of the sins of the age together. Christ’s promise of rest ranges over the people described through either ground. -/
theorem hilarys_two_burdens_identify_two_grounds_of_the_invitation_in_matthew_eleven
    {P : Type}
    (laborer sinner : P)
    (laborsUnderLaw burdenedBySin invited : P → Prop)
    (labor : laborsUnderLaw laborer)
    (burden : burdenedBySin sinner)
    (invitation : ∀ p, laborsUnderLaw p ∨ burdenedBySin p → invited p) :
    invited laborer ∧ invited sinner := ⟨invitation laborer (Or.inl labor),invitation sinner (Or.inr burden)⟩

/-- I-II.107.4, co.. Augustine’s letter to Januarius distinguishes the few sacraments from oppressive later customs. The inherited comparison of external and inward difficulty is now combined with this scope limit. -/
theorem fewer_external_observances_and_unequal_interior_difficulty_can_coexist_with_a_later_local_custom_that_burdens_its_observers
    {L C : Type}
    (earlier gospel : L)
    (custom : C)
    (lighterOutward harderInward : L → L → Prop)
    (locallyEnforced burdensome dominical : C → Prop)
    (few : lighterOutward gospel earlier)
    (motive : harderInward gospel earlier)
    (order : ∀ x y, harderInward x y → ¬ harderInward y x)
    (customCase : locallyEnforced custom ∧ burdensome custom ∧ ¬ dominical custom) :
    ¬ (∀ x y, lighterOutward x y → harderInward y x) ∧ ¬ (∀ c, locallyEnforced c → burdensome c → dominical c) := by
  have scales := Aquinas.MoralLawFulfillment.outward_burden_and_inward_difficulty_are_distinct lighterOutward harderInward earlier gospel few motive order
  exact ⟨scales,fun all => customCase.2.2 (all custom customCase.1 customCase.2.1)⟩

end Aquinas.WhatTheSeedContainsAndHowLoveBearsTheYoke
