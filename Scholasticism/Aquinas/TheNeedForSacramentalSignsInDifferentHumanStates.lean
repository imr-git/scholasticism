import Scholasticism.Aquinas.InstitutionWordsAndTheIntegrityOfTheSacramentalSign

namespace Aquinas.TheNeedForSacramentalSignsInDifferentHumanStates

/-- III.61.1, arg. 1. The objection invokes 1 Timothy 4:8 and the materiality of the rite. It has to assign the work of the entire rite to the merely bodily exercise of Paul’s warning. -/
theorem the_restriction_of_pauline_bodily_exercise_would_apply_if_the_rite_were_purely_bodily
    {E : Type}
    (rite : E)
    (merelyBodily necessary : E → Prop)
    (classification : merelyBodily rite)
    (paulineLimit : ∀ e, merelyBodily e → ¬ necessary e) :
    ¬ necessary rite := paulineLimit _ classification

/-- III.61.1, ad 1. Aquinas grants that bare bodily exercise has a limited use. Sacramental exercise has an additional relation to spiritual things through signification and causation. The first is enough to distinguish the rite from a purely bodily exercise. -/
theorem the_rites_spiritual_signification_and_effect_exclude_classifying_its_exercise_as_purely_bodily
    {E : Type}
    (rite : E)
    (bodily signifiesSpiritual merelyBodily : E → Prop)
    (action : bodily rite)
    (sign : signifiesSpiritual rite)
    (meaning : ∀ e, merelyBodily e → ¬ signifiesSpiritual e) :
    bodily rite ∧ ¬ merelyBodily rite := ⟨action,fun h => meaning _ h sign⟩

/-- III.61.1, arg. 2. The objection reads God’s assurance to Paul in 2 Corinthians 12 as excluding the need for any sacrament. The extra premise treats every sacramental means as a further source of salvation outside grace. -/
theorem the_sufficiency_of_grace_would_exclude_sacramental_means_only_if_they_were_independent_supplements_to_grace
    {M : Type}
    (rite : M)
    (independent necessary : M → Prop)
    (sufficiency : ∀ m, independent m → ¬ necessary m)
    (outsideGrace : independent rite) :
    ¬ necessary rite := sufficiency _ outsideGrace

/-- III.61.1, ad 2. The reply distinguishes the sufficient cause from the human manner of receiving its effect. On the instituted order the sacrament can mediate the reception of grace, and grace in turn is what saves. -/
theorem grace_given_in_a_manner_suited_to_the_recipient_remains_the_cause_of_the_recipients_salvation
    {P : Type}
    (recipient : P)
    (receivesThroughRite hasGrace saved : P → Prop)
    (reception : receivesThroughRite recipient)
    (mode : ∀ p, receivesThroughRite p → hasGrace p)
    (efficacy : ∀ p, hasGrace p → saved p) :
    hasGrace recipient ∧ saved recipient := ⟨mode _ reception,efficacy _ (mode _ reception)⟩

/-- III.61.1, arg. 3. The objection invokes reconciliation in Romans 5, moving from the sufficiency of the Passion as common cause to the redundancy of its application by a sacrament. The additional rule would make a benefit available to every person already received by every person. -/
theorem a_cause_sufficient_for_all_would_exclude_a_means_of_application_only_if_every_benefit_were_already_individually_applied
    {P : Type}
    (available received : P → Prop)
    (common : ∀ p, available p)
    (immediate : ∀ p, available p → received p) :
    ∀ p, received p := fun p => immediate p (common p)

/-- III.61.1, ad 3. Baptism into Christ’s death in Romans 6 identifies the source of the rite’s power. III.49.1 had distinguished universal availability from an effect received individually. Reusing its deduction makes the conditions on application explicit. -/
theorem the_common_sufficiency_of_the_passion_can_be_preserved_in_its_personal_application_by_a_sacrament
    {P : Type}
    (one other : P)
    (available applied pardoned : P → Prop)
    (common : ∀ p, available p)
    (rite : applied one)
    (absence : ¬ applied other)
    (fruit : ∀ p, available p → applied p → pardoned p)
    (need : ∀ p, pardoned p → applied p) :
    (pardoned one ∧ available other) ∧ ¬ pardoned other := Aquinas.FromTheCommonCauseToTheIndividualRecipient.one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it one other available applied pardoned common rite absence fruit need

/-- III.61.1, s. c.. Augustine says a religious community is held together by participation in visible signs. Combining this with Aquinas’s premise about union in the true religion gives the derived need in the order being considered. -/
theorem augustines_account_of_visible_signs_in_a_religious_community_yields_a_condition_on_membership
    {P : Type}
    (inCommunity joinedBySigns savedInOrder : P → Prop)
    (religion : ∀ p, savedInOrder p → inCommunity p)
    (augustine : ∀ p, inCommunity p → joinedBySigns p) :
    ∀ p, savedInOrder p → joinedBySigns p := fun p h => augustine p (religion p h)

/-- III.61.1, co.. The third reason for institution concerns human activity. Lombard IV.1 c.5 gives the same rationale of a wholesome occupation displacing a harmful one. Aquinas combines this with instruction through the senses and a remedial response to disordered attachment. -/
theorem the_use_of_a_wholesome_sensible_exercise_may_displace_a_harmful_occupation_while_other_bodily_exercises_do_not
    {E : Type}
    (rite harmful : E)
    (occupies wholesome diverts injures : E → Prop)
    (practice : occupies rite ∧ wholesome rite)
    (rationale : ∀ e, occupies e → wholesome e → diverts e)
    (alternative : occupies harmful ∧ injures harmful)
    (opposition : ∀ e, injures e → ¬ wholesome e) :
    (diverts rite ∧ ¬ wholesome harmful) ∧ ¬ (∀ e, occupies e → wholesome e) := Lombard.being_occupied_in_a_helpful_work_can_reduce_an_occasion_of_temptation_without_making_every_occupation_helpful rite harmful occupies wholesome diverts injures practice rationale alternative opposition

/-- III.61.2, arg. 1. The objection retains the earlier need for grace and extends the rule about sacramental means across distinct human states. It is the extension of the mode, not the need for grace, that the reply contests. -/
theorem the_need_of_grace_in_innocence_requires_a_sacrament_only_if_every_reception_of_grace_requires_the_same_means
    {S : Type}
    (innocence : S)
    (needsGrace needsSign : S → Prop)
    (grace : needsGrace innocence)
    (transfer : ∀ s, needsGrace s → needsSign s) :
    needsSign innocence := transfer _ grace

/-- III.61.2, ad 1. Aquinas says that grace was needed and received spiritually and invisibly. This gives an instance supporting the need of grace without the asserted necessity of a sensible sign. -/
theorem an_invisible_reception_of_grace_in_innocence_prevents_an_inference_from_every_need_of_grace_to_a_sensible_sign
    {S : Type}
    (innocence : S)
    (needsGrace needsSensibleSign : S → Prop)
    (grace : needsGrace innocence)
    (invisible : ¬ needsSensibleSign innocence) :
    ¬ (∀ s, needsGrace s → needsSensibleSign s) := fun all => invisible (all _ grace)

/-- III.61.2, arg. 2. The objection transfers present needs to innocence under identity of human nature. Its additional premise disregards a change in the condition of that nature. -/
theorem the_identity_of_human_nature_before_and_after_the_fall_would_settle_the_need_for_a_sign_if_nature_alone_fixed_that_need
    {S N : Type}
    (before after : S)
    (nature : S → N)
    (needsSign : S → Prop)
    (common : nature before = nature after)
    (present : needsSign after)
    (sufficient : ∀ a b, nature a = nature b → (needsSign a ↔ needsSign b)) :
    needsSign before := (sufficient _ _ common).mpr present

/-- III.61.2, ad 2. Aquinas grants identity of nature. His account of original rectitude gives a different condition for receiving perfection in the higher soul. Present dependence consequently cannot be inferred from nature alone. -/
theorem one_nature_can_be_considered_in_two_states_with_different_dependence_on_outward_signs
    {S N : Type}
    (before after : S)
    (nature : S → N)
    (depends : S → Prop)
    (common : nature before = nature after)
    (original : ¬ depends before)
    (later : depends after) :
    ¬ (∀ a b, nature a = nature b → (depends a ↔ depends b)) := fun all => original ((all _ _ common).mpr later)

/-- III.61.2, arg. 3. Genesis 2 gives the original institution and Ephesians 5 calls marriage a great sacrament. Moving the later designation back to the original institution requires an additional inference about its aspect and necessity. -/
theorem the_institution_of_marriage_in_genesis_would_establish_sacramental_necessity_in_innocence_if_its_instituted_aspect_were_unchanging
    {S : Type}
    (innocence : S)
    (marriage needsSacrament : S → Prop)
    (genesis : marriage innocence)
    (transfer : ∀ s, marriage s → needsSacrament s) :
    needsSacrament innocence := transfer _ genesis

/-- III.61.2, ad 3. Lombard IV.2 c.1 affirms the office before the Fall and assigns remedy to the later condition. Aquinas describes the original institution as an office of nature, with its prefiguration of Christ and the Church consequent upon it. The deduction uses their common distinction of office and remedy and separately includes the figural reading. -/
theorem the_natural_office_of_marriage_in_innocence_and_its_later_remedial_function_need_not_have_the_same_institutional_ground
    {S : Type}
    (innocence fallen : S)
    (office remedy corruption figures : S → Prop)
    (original : office innocence)
    (integrity : ¬ corruption innocence)
    (therapy : ∀ s, remedy s → corruption s)
    (later : remedy fallen)
    (ephesians : figures innocence) :
    (office innocence ∧ ¬ remedy innocence ∧ remedy fallen) ∧ figures innocence := ⟨Lombard.an_institution_can_acquire_a_remedial_end_after_its_original_office innocence fallen office remedy corruption original integrity therapy later,ephesians⟩

/-- III.61.2, s. c.. Matthew 9 gives the healthy person as one who does not need a physician in that respect. Applying the article’s remedy principle to innocence excludes the specific necessity arising from the wounds of sin. -/
theorem the_gospel_principle_on_the_physician_excludes_remedial_need_in_an_unwounded_state
    {S : Type}
    (innocence : S)
    (injured needsRemedy : S → Prop)
    (integrity : ¬ injured innocence)
    (medicine : ∀ s, needsRemedy s → injured s) :
    ¬ needsRemedy innocence := Aquinas.Tertia.an_orderly_state_without_an_injury_has_no_need_of_a_remedy_as_remedy S innocence injured needsRemedy integrity medicine

/-- III.61.3, arg. 1. The objection orders earlier rites before the Passion and applies the maxim that the effect does not precede its efficient cause. This excludes the relevant relation only if it is the efficient relation so defined. -/
theorem an_effect_of_the_passion_cannot_precede_it_under_an_exclusively_temporal_model_of_the_cause
    {E : Type}
    (rite passion : E)
    (earlier efficientEffectOf : E → E → Prop)
    (time : earlier rite passion)
    (principle : ∀ e c, efficientEffectOf e c → ¬ earlier e c) :
    ¬ efficientEffectOf rite passion := fun h => principle _ _ h time

/-- III.61.3, ad 1. Aquinas explicitly names a final cause. The sign adumbrates a future event. Its end can be earlier in intention without occurring before the rite. The two sorts of priority therefore can have different orders. -/
theorem the_passion_can_be_the_future_end_intended_in_the_establishment_of_an_earlier_sign
    {E : Type}
    (rite passion : E)
    (precedesInTime intendedEnd : E → E → Prop)
    (time : precedesInTime rite passion)
    (purpose : intendedEnd rite passion)
    (order : ∀ x y, precedesInTime x y → ¬ precedesInTime y x) :
    intendedEnd rite passion ∧ ¬ precedesInTime passion rite := ⟨purpose,order _ _ time⟩

/-- III.61.3, arg. 2. The objection counts the whole interval after the Fall and before the Incarnation as one state, then applies Augustine’s rule that signs fit their time. Its premise presupposes sameness in every relevant respect. -/
theorem uniformity_of_all_relevant_human_conditions_would_make_a_change_in_the_rites_inappropriate_under_a_uniform_fittingness_rule
    {S : Type}
    (beforeMoses mosaic : S)
    (sameCondition sameRites : S → S → Prop)
    (uniform : sameCondition beforeMoses mosaic)
    (criterion : ∀ x y, sameCondition x y → sameRites x y) :
    sameRites beforeMoses mosaic := criterion _ _ uniform

/-- III.61.3, ad 2. The reply grants one object of trust before Christ but distinguishes growing explicitness of revelation and increasing obscuration through sin. A more determined written form can therefore arise while faith retains the same future object. -/
theorem a_common_faith_in_the_future_christ_can_accompany_a_change_in_how_explicitly_it_is_professed
    {S F : Type}
    (earlier mosaic : S)
    (objectOfFaith : S → F)
    (fixedForms : S → Prop)
    (faith : objectOfFaith earlier = objectOfFaith mosaic)
    (early : ¬ fixedForms earlier)
    (written : fixedForms mosaic) :
    objectOfFaith earlier = objectOfFaith mosaic ∧ ¬ (∀ x y, objectOfFaith x = objectOfFaith y → (fixedForms x ↔ fixedForms y)) := ⟨faith,fun all => early ((all _ _ faith).mpr written)⟩

/-- III.61.3, arg. 3. The objection invokes Hebrews 7 against the claim that every later figure resembles the fulfillment more closely in every respect. The earlier bread and wine and the Mosaic lamb fall differently under the comparison of material. -/
theorem melchizedeks_earlier_bread_and_wine_challenge_a_single_scale_of_similarity_to_the_eucharist
    {E : Type}
    (offering lamb : E)
    (earlier moreLikeInMatter : E → E → Prop)
    (genesis : earlier offering lamb)
    (material : moreLikeInMatter offering lamb)
    (strict : ∀ a b, moreLikeInMatter a b → ¬ moreLikeInMatter b a) :
    ¬ (∀ a b, earlier a b → moreLikeInMatter b a) := fun all => strict _ _ material (all _ _ genesis)

/-- III.61.3, ad 3. Lombard IV.8 c.2 uses Genesis 14 and Ambrose to establish the earlier figure in bread and wine. Aquinas coordinates this with the closer Mosaic likeness to the reality signified by the Eucharist, namely the Passion. Temporal priority and the two respects of resemblance can all be preserved. -/
theorem melchizedek_can_be_prior_in_the_material_figure_while_the_mosaic_lamb_more_closely_represents_the_passion
    {E : Type}
    (offering lamb : E)
    (date : E → Nat)
    (foreshadows mosaic resemblesPassion : E → Prop)
    (breadWine : foreshadows offering)
    (law : mosaic lamb)
    (earlier : date offering < date lamb)
    (paschal : resemblesPassion lamb) :
    (∃ r s, foreshadows r ∧ mosaic s ∧ date r < date s) ∧ resemblesPassion lamb := ⟨(Lombard.the_earlier_figure_of_bread_and_wine_establishes_priority_in_figure offering lamb date foreshadows mosaic breadWine law earlier).1,paschal⟩

/-- III.61.3, s. c.. Augustine describes the earlier sacraments as heralds of Christ. Aquinas takes the faith of an earlier believer and its outward profession under a sign together to obtain the relevant anticipatory case. -/
theorem augustines_prospective_signs_can_give_a_sensible_profession_of_faith_in_christs_future_advent
    {P O : Type}
    (fathers : P)
    (advent : O)
    (trusts professes : P → O → Prop)
    (faith : trusts fathers advent)
    (sign : ∀ p o, trusts p o → professes p o) :
    ∃ x, trusts fathers x ∧ professes fathers x := Aquinas.Tertia.faith_in_a_future_savior_can_be_expressed_through_a_prospective_sign P O fathers advent trusts professes faith sign

/-- III.61.4, arg. 1. The objection reads the coming of truth in John 1 as the end of every sign. Its premise makes every sign of the truth exclusively a forecast of what has yet to come. -/
theorem if_every_sign_had_only_an_anticipatory_function_its_use_would_cease_with_the_coming_of_its_referent
    {R : Type}
    (commemorative : R)
    (pertainsAfter stillAType : R → Prop)
    (fulfilled : pertainsAfter commemorative)
    (restriction : ∀ r, pertainsAfter r → ¬ stillAType r) :
    ¬ stillAType commemorative := restriction _ fulfilled

/-- III.61.4, ad 1. Dionysius’s three states distinguish anticipatory figures, reception under signs in the New Law and direct vision in glory. Paul’s mirror language leaves knowledge through signs in the middle state. -/
theorem fulfillment_of_an_older_figure_does_not_equate_present_knowledge_through_signs_with_the_final_vision
    {S : Type}
    (present glory : S)
    (seesThroughSigns seesDirectly : S → Prop)
    (paul : seesThroughSigns present)
    (limit : ¬ seesDirectly present)
    (endState : seesDirectly glory) :
    (seesThroughSigns present ∧ ¬ seesDirectly present) ∧ present ≠ glory := ⟨⟨paul,limit⟩,fun same => limit (same ▸ endState)⟩

/-- III.61.4, arg. 2. Galatians 4 refers to an earlier condition and its passing. Equating every use of a physical element with servitude under the elements would extend the objection to the new rites. -/
theorem pauls_objection_to_servitude_under_elements_would_exclude_new_rites_if_using_an_element_always_implied_such_servitude
    {R : Type}
    (baptism : R)
    (usesElement servitude : R → Prop)
    (maturity : ¬ servitude baptism)
    (equivalence : ∀ r, usesElement r → servitude r) :
    ¬ usesElement baptism := fun h => maturity (equivalence _ h)

/-- III.61.4, ad 2. Aquinas reads Paul’s weak elements in relation to the absence of the power to confer grace. A new rite with material signs and a different causal relation does not fall under that description merely through its matter. -/
theorem the_same_presence_of_sensible_matter_does_not_make_the_earlier_and_later_rites_equal_in_efficacy
    {R : Type}
    (earlier later : R)
    (material givesGrace : R → Prop)
    (oldSign : material earlier)
    (newSign : material later)
    (limit : ¬ givesGrace earlier)
    (gift : givesGrace later) :
    (material earlier ∧ material later) ∧ ¬ (∀ x y, material x → material y → (givesGrace x ↔ givesGrace y)) := ⟨⟨oldSign,newSign⟩,fun all => limit ((all _ _ oldSign newSign).mpr gift)⟩

/-- III.61.4, arg. 3. James 1 speaks of divine immutability. If every temporal change in what is commanded required a change of divine will, a constant will would prohibit different prescriptions. -/
theorem different_commanded_rites_would_imply_a_change_of_will_if_the_will_were_identical_to_one_time_independent_command
    {S : Type}
    (earlier later : S)
    (samePrescription sameWill : S → S → Prop)
    (james : sameWill earlier later)
    (rule : ∀ x y, sameWill x y → samePrescription x y) :
    samePrescription earlier later := rule _ _ james

/-- III.61.4, ad 3. Aquinas compares the differing temporal ordinances with one householder’s directions for different seasons. A single rule for the household can map the two seasons to distinct acts, just as the one plan fits signs to future and accomplished grace. -/
theorem a_constant_plan_can_prescribe_different_actions_for_winter_and_summer
    {S A : Type}
    (winter summer : S)
    (first second : A)
    (schedule : S → A)
    (cold : schedule winter = first)
    (warm : schedule summer = second)
    (different : first ≠ second) :
    schedule winter ≠ schedule summer ∧ winter ≠ summer := by
  have change : schedule winter ≠ schedule summer := fun eq => different (cold.symm.trans (eq.trans warm))
  exact ⟨change,fun same => change (congrArg schedule same)⟩

/-- III.61.4, s. c.. Augustine’s Contra Faustum XIX describes the earlier rites as fulfilled and the later observances as fewer and more efficacious. The latter supplies a counterexample to a complete cessation of sacramental practice. -/
theorem augustines_account_of_fulfillment_and_replacement_preserves_the_existence_of_sacraments_after_christ
    {R : Type}
    (newRite : R)
    (afterChrist instituted : R → Prop)
    (augustine : afterChrist newRite ∧ instituted newRite) :
    ¬ (∀ r, afterChrist r → ¬ instituted r) := fun all => all _ augustine.1 augustine.2

end Aquinas.TheNeedForSacramentalSignsInDifferentHumanStates
