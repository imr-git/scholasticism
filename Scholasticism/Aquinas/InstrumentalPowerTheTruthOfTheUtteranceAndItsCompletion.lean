import Scholasticism.Aquinas.TheChaliceTheCovenantAndItsWitnesses

namespace Aquinas.InstrumentalPowerTheTruthOfTheUtteranceAndItsCompletion

/-- III.78.4, arg. 1. The objection reads the sole power of the Spirit as excluding both other principals and any participating instrument. The reply distinguishes these scopes. -/
theorem the_damascene_attribution_to_the_spirit_alone_excludes_created_instruments_only_if_alone_rules_out_every_subordinate_cause
    {A : Type}
    (spirit words : A)
    (effects : A → Prop)
    (soleActor : ∀ a, effects a → a = spirit)
    (creature : words ≠ spirit) :
    ¬ effects words := fun h => creature (soleActor _ h)

/-- III.78.4, ad 1. Aquinas uses the craftsman and hammer. The distinction developed at III.77.3 permits a subordinate instrument to contribute without possessing the principal’s independent power. -/
theorem sole_principal_causality_is_consistent_with_taking_part_as_a_dependent_instrument
    {A : Type}
    (words god : A)
    (actsThrough : A → A → Prop)
    (sufficientInItself contributes : A → Prop)
    (commission : actsThrough words god)
    (principal : sufficientInItself god)
    (instrument : ∀ x y, actsThrough x y → sufficientInItself y → contributes x)
    (derivative : ¬ sufficientInItself words) :
    contributes words ∧ ¬ (∀ a, contributes a → sufficientInItself a) := Aquinas.ActingUnderANewConditionAndTheLossOfTheSign.an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own words god actsThrough sufficientInItself contributes commission principal instrument derivative

/-- III.78.4, arg. 2. The objector transfers the exclusion in creation and the formation of Christ’s body to every work of comparable miraculous character. -/
theorem the_comparison_with_creation_rules_out_created_contribution_only_if_all_miracles_have_the_same_exclusion_of_instruments
    {E : Type}
    (creation consecration : E)
    (miraculous usesCreatedInstrument : E → Prop)
    (works : miraculous creation ∧ miraculous consecration)
    (creationRule : ¬ usesCreatedInstrument creation)
    (equivalence : ∀ x y, miraculous x → miraculous y → (usesCreatedInstrument x ↔ usesCreatedInstrument y)) :
    ¬ usesCreatedInstrument consecration := fun h => creationRule ((equivalence _ _ works.1 works.2).2 h)

/-- III.78.4, ad 2. Aquinas expressly invokes the absence of any term of created instrumental action at creation. I.45.5 derives exclusivity from that absence. Here the heavenly and earthly examples have different substrates and the conclusion is restricted to creating. -/
theorem the_exclusion_of_a_material_instrument_from_creation_depends_on_a_condition_absent_from_eucharistic_conversion
    {A M : Type}
    (god : A)
    (creates principal instrument : A → Prop)
    (uses : A → M → Prop)
    (modes : ∀ a, creates a → principal a ∨ instrument a)
    (first : ∀ a, principal a → creates a → a = god)
    (substrate : ∀ a, instrument a → ∃ m, uses a m)
    (creationRule : ∀ a m, creates a → ¬ uses a m) :
    ∀ a, creates a → a = god := Aquinas.Prima.creation_excludes_an_independently_creating_instrument A M god creates principal instrument uses modes first substrate creationRule

/-- III.78.4, arg. 3. The objection carries the composition and duration of the spoken words across to the power that signifies one effect. -/
theorem successive_sound_would_exclude_an_instantaneous_effect_if_the_effect_had_to_be_extended_over_the_same_interval
    {E : Type}
    (words : E)
    (temporallyExtended effectsAtOnce : E → Prop)
    (speech : temporallyExtended words)
    (parallel : ∀ e, temporallyExtended e → ¬ effectsAtOnce e) :
    ¬ effectsAtOnce words := parallel _ speech

/-- III.78.4, ad 3. The previous proof at III.75.7 distinguishes the durations of speech and effect. Each earlier word is needed for the meaning completed at the end. None of this requires the complete power to be spread across the earlier syllables. -/
theorem completion_of_one_meaning_at_the_last_word_can_fix_one_instant_of_efficacy_for_a_successive_utterance
    {T : Type}
    (early finish : T)
    (meaningComplete works : T → Prop)
    (unfinished : ¬ meaningComplete early)
    (whole : meaningComplete finish)
    (relation : ∀ t, works t ↔ meaningComplete t) :
    (¬ works early ∧ works finish) ∧ early ≠ finish := Aquinas.TheLastInstantAndTheGrammarOfConversion.a_successively_spoken_form_can_acquire_its_efficacy_only_at_the_completion_of_its_meaning early finish meaningComplete works unfinished whole relation

/-- III.78.4, s. c.. Ambrose moves from making what did not exist to changing what already exists. The lesser-to-greater comparison is a positive claim about the Word’s power and does not by itself assign autonomous power to the human minister. -/
theorem ambroses_argument_from_creation_to_conversion_compares_the_divine_words_power_over_two_different_effects
    {A : Type}
    (word : A)
    (canCreate canConvert : A → Prop)
    (creation : canCreate word)
    (comparison : ∀ a, canCreate a → canConvert a) :
    canCreate word ∧ canConvert word := ⟨creation,comparison _ creation⟩

/-- III.78.4, co.. The determination contests a sign understood merely as the occasion of a divine act. Aquinas assigns an instrumental power by derivation from Christ whose words the minister uses. -/
theorem the_ministers_words_receive_their_efficacy_from_christs_command_under_the_articles_instrumental_account
    {E : Type}
    (words : E)
    (spokenAsChrist receives acts : E → Prop)
    (ministry : spokenAsChrist words)
    (mandate : ∀ x, spokenAsChrist x → receives x)
    (instrument : ∀ x, receives x → acts x) :
    acts words := Aquinas.Tertia.words_can_have_instrumental_efficacy_when_the_power_is_received_from_christ E words spokenAsChrist receives acts ministry mandate instrument

/-- III.78.5, arg. 1. The objection fixes the demonstrative to the substance as bread at the beginning of the utterance and keeps that description as the subject of the final predication. -/
theorem the_pronoun_would_force_an_identification_of_bread_with_body_if_its_referent_were_rigidly_fixed_as_bread_when_first_pronounced
    {E : Type}
    (indicated bread body : E)
    (early : indicated = bread)
    (distinction : bread ≠ body) :
    indicated ≠ body := fun h => distinction (early.symm.trans h)

/-- III.78.5, ad 1. Aquinas assigns the demonstrative a substantial referent without fixing its particular nature in advance. The earlier proof at III.75.8 models the change of predication without allowing continuing bread as the predicate’s bearer. -/
theorem the_demonstrative_can_track_what_is_under_the_appearances_without_asserting_the_survival_of_bread_at_completion
    {E T : Type}
    (gift : E)
    (before after : T)
    (bread body : E → T → Prop)
    (prior : bread gift before)
    (present : body gift after)
    (conversion : ¬ bread gift after) :
    (∃ x, bread x before ∧ body x after) ∧ ¬ (∀ x, body x after → bread x after) ∧ before ≠ after := Aquinas.TheLastInstantAndTheGrammarOfConversion.a_demonstrative_tracking_the_gift_across_the_change_does_not_predicate_the_body_of_still_existing_bread gift before after bread body prior present conversion

/-- III.78.5, arg. 2. The objection conflates what provides sensory access with what the deictic word denotes. It excludes both possible identifications of the visible species with the body or its own qualities. -/
theorem if_sensible_demonstration_always_picked_out_the_accidents_the_words_could_identify_neither_the_body_nor_its_own_accidents
    {E : Type}
    (referent appearance body : E)
    (demonstration : referent = appearance)
    (difference : appearance ≠ body) :
    referent ≠ body := fun h => difference (demonstration.symm.trans h)

/-- III.78.5, ad 2. The visible qualities make the gesture determinate, while the word points to the content beneath them. Aquinas denies that the qualities thus inform the content after conversion. -/
theorem an_appearance_can_supply_the_point_of_demonstration_without_being_the_thing_demonstrated_or_inhering_in_it
    {F E : Type}
    (appearance : F)
    (body : E)
    (indicated : F → E)
    (inheres : F → E → Prop)
    (reference : indicated appearance = body)
    (alien : ¬ inheres appearance body) :
    indicated appearance = body ∧ ¬ (∀ f, inheres f (indicated f)) := ⟨reference,fun h => alien (reference ▸ h appearance)⟩

/-- III.78.5, arg. 3. The objection treats the efficient cause’s natural priority as fixing an earlier temporal evaluation of the statement. -/
theorem causal_priority_would_make_the_signification_temporally_earlier_only_under_a_rule_identifying_the_two_orders
    {E T : Type}
    (saying conversion : E)
    (time : E → T)
    (causes : E → E → Prop)
    (cause : causes saying conversion)
    (distinctTimes : ∀ x y, causes x y → time x ≠ time y) :
    time saying ≠ time conversion := distinctTimes _ _ cause

/-- III.78.5, ad 3. The sign is prior in the order of nature as an efficient cause. Aquinas puts the completion of its signification and the effect at the same instant. -/
theorem simultaneous_cause_and_effect_supply_a_counterexample_to_temporal_priority_as_a_condition_of_all_natural_priority
    {E T : Type}
    (saying gift : E)
    (naturalPriority : E → E → Prop)
    (time : E → T)
    (priority : naturalPriority saying gift)
    (instant : time saying = time gift) :
    naturalPriority saying gift ∧ ¬ (∀ x y, naturalPriority x y → time x ≠ time y) := ⟨priority,fun h => h _ _ priority instant⟩

/-- III.78.5, s. c.. John 14 supplies Christ’s identification of himself with truth. To apply this to the ministerial utterance, the counterargument requires that its assertion belongs to the person of Christ. -/
theorem the_inference_to_the_truth_of_the_words_depends_on_the_person_speaking_and_the_testimony_of_john
    {U P : Type}
    (saying : U)
    (christ : P)
    (spokenAs : U → P)
    (truthfulSpeaker : P → Prop)
    (trueSaying : U → Prop)
    (representation : spokenAs saying = christ)
    (john : truthfulSpeaker christ)
    (reliability : ∀ u, truthfulSpeaker (spokenAs u) → trueSaying u) :
    trueSaying saying := reliability _ (representation.symm ▸ john)

/-- III.78.5, co.. Aquinas contrasts practical sense, which effects what it signifies, with a purely speculative report. A real change of truth value for the common description under the species excludes the proposed paraphrase as an identity true at both stages. -/
theorem an_effective_utterance_can_make_a_previously_untrue_predication_true_at_completion_and_therefore_does_more_than_repeat_a_tautology
    {T : Type}
    (before after : T)
    (claim selfIdentity : T → Prop)
    (initial : ¬ claim before)
    (effective : claim after)
    (identityRule : ∀ t, selfIdentity t) :
    (claim after ∧ ¬ claim before) ∧ ¬ (∀ t, claim t ↔ selfIdentity t) := ⟨⟨effective,initial⟩,fun h => initial ((h _).2 (identityRule before))⟩

/-- III.78.6, arg. 1. The objection places the body under the first sign and excludes blood before the chalice is consecrated. The latter rests on the exclusion of real concomitance. -/
theorem an_earlier_presence_of_the_body_would_require_bloodlessness_only_if_blood_were_present_exclusively_by_the_separate_chalice_formula
    {T : Type}
    (first : T)
    (body blood chaliceDone : T → Prop)
    (gift : body first)
    (beforeCup : ¬ chaliceDone first)
    (onlyMode : ∀ t, blood t → chaliceDone t) :
    body first ∧ ¬ blood first := ⟨gift,fun h => beforeCup (onlyMode _ h)⟩

/-- III.78.6, ad 1. At the bread the blood accompanies the body, and at the wine the body accompanies the blood. The result at III.76.2 distinguishes the two direct terms from concomitant presence. -/
theorem the_direct_terms_of_bread_and_wine_can_differ_while_the_body_and_blood_are_already_joined_in_the_risen_christ
    {A S : Type}
    (first secondForm : A)
    (bread wine : S)
    (kind : A → S)
    (united : A → Prop)
    (breadAct : kind first = bread)
    (wineAct : kind secondForm = wine)
    (species : bread ≠ wine)
    (bodyInCup : united secondForm) :
    (kind first ≠ kind secondForm ∧ first ≠ secondForm) ∧ united secondForm := Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul.the_second_act_can_terminate_directly_in_blood_while_the_body_is_present_through_actual_union first secondForm bread wine kind united breadAct wineAct species bodyInCup

/-- III.78.6, arg. 2. The objector treats the unity of the rite as fixing one undifferentiated completion. The response distinguishes a composite perfection of food and drink. -/
theorem the_analogy_with_three_immersions_requires_the_two_eucharistic_forms_to_contribute_to_one_simple_effect_in_the_same_way
    {R : Type}
    (eucharist : R)
    (oneRite waitsForAll : R → Prop)
    (unity : oneRite eucharist)
    (analogy : ∀ r, oneRite r → waitsForAll r) :
    waitsForAll eucharist := analogy _ unity

/-- III.78.6, ad 2. Aquinas characterizes the eucharistic unity by food and drink each with its own perfection. The several immersions in his contrasting case are ordered to a single simple effect. -/
theorem a_whole_with_two_perfections_can_lack_its_full_complement_when_the_first_of_its_parts_is_already_complete
    {T : Type}
    (first : T)
    (food drink whole : T → Prop)
    (foodGiven : food first)
    (drinkLater : ¬ drink first)
    (composition : ∀ t, whole t ↔ food t ∧ drink t) :
    food first ∧ ¬ whole first ∧ ¬ (∀ t, food t → whole t) := by
  have incomplete := fun h => drinkLater (((composition _).1 h).2)
  exact ⟨foodGiven,incomplete,fun h => incomplete (h _ foodGiven)⟩

/-- III.78.6, arg. 3. The analogy from the words before the last word presupposes that both forms compose one assertion with one truth condition. -/
theorem the_delay_until_the_last_word_of_one_formula_would_delay_the_first_formula_until_the_chalice_only_if_both_belonged_to_one_assertion
    {F : Type}
    (bread : F)
    (partOfOneSentence waitsForChalice : F → Prop)
    (grouped : partOfOneSentence bread)
    (composition : ∀ f, partOfOneSentence f → waitsForChalice f) :
    waitsForChalice bread := composition _ grouped

/-- III.78.6, ad 3. Words within one formula enter one statement. The other formula has a different statement. Membership in the second is not implied by needing all the words in the first. -/
theorem several_words_completing_one_assertion_differ_from_two_formulas_each_completing_its_own_assertion
    {U S : Type}
    (firstWord lastWord chaliceWord : U)
    (sentence : U → S)
    (oneForm : sentence firstWord = sentence lastWord)
    (separate : sentence lastWord ≠ sentence chaliceWord) :
    sentence firstWord ≠ sentence chaliceWord ∧ sentence firstWord = sentence lastWord := ⟨fun h => separate (oneForm.symm.trans h),oneForm⟩

/-- III.78.6, s. c.. The counterauthority appeals to the liturgical practice after the first form. It depends on the appropriateness of the adoration offered at that stage. -/
theorem the_elevation_for_adoration_supplies_a_witness_before_the_chalice_if_the_practice_presupposes_current_presence
    {T : Type}
    (first : T)
    (adored fitting present chaliceDone : T → Prop)
    (practice : adored first ∧ fitting first)
    (beforeCup : ¬ chaliceDone first)
    (norm : ∀ t, adored t → fitting t → present t) :
    ∃ t, present t ∧ ¬ chaliceDone t := ⟨first,norm _ practice.1 practice.2,beforeCup⟩

/-- III.78.6, co.. Aquinas gives a semantic argument in addition to the liturgical appeal. The truth of a completed present assertion about the body requires the gift at that time. If the second form alone made the first true, it would instead promise a future effect. -/
theorem a_true_present_tense_assertion_at_completion_excludes_deferral_of_its_signified_effect_to_the_second_formula
    {T : Type}
    (first : T)
    (completeTruePresence gift chaliceDone : T → Prop)
    (assertion : completeTruePresence first)
    (presentTense : ∀ t, completeTruePresence t → gift t)
    (beforeCup : ¬ chaliceDone first) :
    (gift first ∧ ¬ chaliceDone first) ∧ ¬ (∀ t, gift t → chaliceDone t) := by
  have now := presentTense _ assertion
  exact ⟨⟨now,beforeCup⟩,fun h => beforeCup (h _ now)⟩

end Aquinas.InstrumentalPowerTheTruthOfTheUtteranceAndItsCompletion
