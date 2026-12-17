import Scholasticism.Aquinas.WhoCanPetitionAndWhatTheSaintsCanAskDisputed

namespace Aquinas.VoicesAttentionAndTheDurationOfDesireDisputed

/-- II-II.83.12, arg. 1. The objection takes the audible form of prayer as a way of informing God. Divine knowledge removes the need for a voice for that purpose. -/
theorem knowledge_of_the_heart_would_make_a_voice_useless_if_its_only_office_were_to_inform_god
    {N : Type}
    (knownToGod needsVoiceToInformGod : N → Prop)
    (desire : N)
    (heart : knownToGod desire)
    (novelty : ∀ n, needsVoiceToInformGod n → ¬ knownToGod n) :
    ¬ needsVoiceToInformGod desire := fun h => novelty desire h heart

/-- II-II.83.12, arg. 2. The objector treats sounds as distractions from contemplation. Excluding voices in general requires that hindrance to apply to every vocal prayer. -/
theorem the_objection_from_distraction_requires_all_audible_prayer_to_hinder_mental_ascent
    {A : Type}
    (vocal distracts assistsAscent : A → Prop)
    (sense : ∀ a, vocal a → distracts a)
    (obstruction : ∀ a, distracts a → ¬ assistsAscent a) :
    ∀ a, vocal a → ¬ assistsAscent a := fun a h => obstruction a (sense a h)

/-- II-II.83.12, arg. 3. The objection treats publicity of sound as contrary to prayer in secret. The inference requires a restriction covering every audible act. -/
theorem the_inner_room_in_matthew_would_rule_out_voice_only_if_audibility_defeated_the_prescribed_secrecy
    {A : Type}
    (vocal audible keepsSecrecy : A → Prop)
    (prayer : A)
    (voice : vocal prayer)
    (sound : ∀ a, vocal a → audible a)
    (exclusion : ∀ a, audible a → ¬ keepsSecrecy a) :
    ¬ keepsSecrecy prayer := exclusion prayer (sound prayer voice)

/-- II-II.83.12, s. c.. The contrary cites the psalmist both crying and making supplication with the voice. The same act bears both descriptions. -/
theorem the_psalms_explicit_cry_with_the_voice_is_an_instance_of_a_vocal_petition
    {A : Type}
    (vocal petition : A → Prop)
    (cry : A)
    (voice : vocal cry)
    (request : petition cry) :
    ∃ a, vocal a ∧ petition a := ⟨cry, voice, request⟩

/-- II-II.83.12, ad 1. The reply distinguishes the worshipper and those listening from God as recipients of an epistemic effect. The reason for the voice can concern the human hearer. -/
theorem an_audible_petition_can_direct_the_listeners_attention_to_what_is_already_known_to_god
    {P N : Type}
    (directsAttention knowsAlready : P → N → Prop)
    (listener god : P)
    (need : N)
    (hearing : directsAttention listener need)
    (divineKnowledge : knowsAlready god need) :
    ∃ n, directsAttention listener n ∧ knowsAlready god n := ⟨need, hearing, divineKnowledge⟩

/-- II-II.83.12, ad 2. The reply contrasts words of devotion with words that concern another matter. Two audible expressions need not distract in the same way. -/
theorem words_can_draw_attention_to_the_object_of_prayer_or_away_from_it_according_to_their_content
    {W : Type}
    (audible drawsAttentionToPrayer distracts : W → Prop)
    (prayerWord unrelatedWord : W)
    (first : audible prayerWord)
    (relevant : drawsAttentionToPrayer prayerWord)
    (second : audible unrelatedWord)
    (unrelated : distracts unrelatedWord) :
    (∃ w, audible w ∧ drawsAttentionToPrayer w) ∧ (∃ w, audible w ∧ distracts w) := ⟨⟨prayerWord, first, relevant⟩, ⟨unrelatedWord, second, unrelated⟩⟩

/-- II-II.83.12, ad 3. Augustine and Chrysostom are cited on Matthew 6. A public act observed without a display motive distinguishes the event of observation from the agent’s intention. -/
theorem being_seen_during_prayer_does_not_entail_praying_in_order_to_be_seen
    {A : Type}
    (seenByOthers intendsDisplay : A → Prop)
    (publicPrayer : A)
    (observed : seenByOthers publicPrayer)
    (intention : ¬ intendsDisplay publicPrayer) :
    ¬ (∀ a, seenByOthers a → intendsDisplay a) := fun h => intention (h publicPrayer observed)

/-- II-II.83.13, arg. 1. The objection moves from worship in spirit and truth to actual attention throughout. This needs an interpretation of spiritual prayer as excluding every lapse. -/
theorem the_objection_from_john_requires_uninterrupted_attention_for_every_instance_of_prayer_in_spirit
    {A : Type}
    (fittingPrayer inSpirit attentiveThroughout : A → Prop)
    (john : ∀ a, fittingPrayer a → inSpirit a)
    (construal : ∀ a, inSpirit a → attentiveThroughout a) :
    ∀ a, fittingPrayer a → attentiveThroughout a := fun a h => construal a (john a h)

/-- II-II.83.13, arg. 2. The objection infers necessary attention from intellectual ascent. Its inference requires the same continuous temporal scope for both predicates. -/
theorem an_account_of_prayer_as_ascent_rules_out_every_lapse_only_if_the_ascent_must_be_actual_at_every_moment
    {A : Type}
    (prayer ascentThroughout attentiveThroughout : A → Prop)
    (scopeOfAscent : ∀ a, prayer a → ascentThroughout a)
    (attention : ∀ a, ascentThroughout a → attentiveThroughout a) :
    ∀ a, prayer a → attentiveThroughout a := fun a h => attention a (scopeOfAscent a h)

/-- II-II.83.13, arg. 3. The objection compares distracted prayer to ignoring a human interlocutor. Applying the charge of disrespect to every lapse requires a premise about its voluntariness or intention. -/
theorem a_charge_of_mockery_from_distraction_requires_a_lapse_to_manifest_contempt
    {A : Type}
    (wanders deliberateDisregard culpable : A → Prop)
    (prayer : A)
    (lapse : wanders prayer)
    (assumption : ∀ a, wanders a → deliberateDisregard a)
    (fault : ∀ a, deliberateDisregard a → culpable a) :
    culpable prayer := fault prayer (assumption prayer lapse)

/-- II-II.83.13, s. c.. The contrary invokes a saintly worshipper whose mind wanders. The instance limits a universal claim about uninterrupted attention. -/
theorem the_psalms_departing_heart_is_read_as_distraction_even_in_a_holy_person_at_prayer
    {A : Type}
    (holyPrayer unbrokenAttention : A → Prop)
    (psalmistsPrayer : A)
    (prayer : holyPrayer psalmistsPrayer)
    (mentalLapse : ¬ unbrokenAttention psalmistsPrayer) :
    ¬ (∀ a, holyPrayer a → unbrokenAttention a) := fun h => mentalLapse (h psalmistsPrayer prayer)

/-- II-II.83.13, ad 1. The reply locates the Spirit’s prompting at the beginning and the subsequent wandering at a later point. Their attribution to the same prayer is consistent. -/
theorem a_prayer_begun_at_the_prompting_of_the_spirit_can_later_suffer_a_lapse_from_weakness
    {A : Type}
    (begunFromSpirit laterLapse praysInSpirit : A → Prop)
    (prayer : A)
    (prompting : begunFromSpirit prayer)
    (weakness : laterLapse prayer)
    (reading : ∀ a, begunFromSpirit a → praysInSpirit a) :
    praysInSpirit prayer ∧ laterLapse prayer := ⟨reading prayer prompting, weakness⟩

/-- II-II.83.13, ad 2. Aquinas speaks of the mind’s limited ability to sustain contemplation. Its ascent at one time and its wandering at a later time distinguish occurrence from persistence. -/
theorem mental_ascent_at_the_beginning_of_prayer_does_not_imply_its_unbroken_continuation
    {T : Type}
    (attending : T → Prop)
    (beginning later : T)
    (ascent : attending beginning)
    (distraction : ¬ attending later) :
    (∃ t, attending t) ∧ ¬ (∀ t, attending t) := ⟨⟨beginning, ascent⟩, fun h => distraction (h later)⟩

/-- II-II.83.13, ad 3. The reply distinguishes deliberate distraction from weakness. Applying the earlier result about effects shows two different consequences for the unintended case. -/
theorem an_unintended_lapse_can_leave_merit_while_interrupting_present_refreshment
    {A : Type}
    (initialCharitableIntention meritorious attentive presentRefreshment : A → Prop)
    (prayer : A)
    (beginning : initialCharitableIntention prayer)
    (merit : ∀ a, initialCharitableIntention a → meritorious a)
    (attention : ∀ a, presentRefreshment a → attentive a)
    (distraction : ¬ attentive prayer) :
    meritorious prayer ∧ ¬ presentRefreshment prayer := Aquinas.PetitionAndPrayer.initial_intention_and_actual_attention_ground_different_effects initialCharitableIntention meritorious attentive presentRefreshment prayer beginning merit attention distraction

/-- II-II.83.14, arg. 1. The objection reads the prohibition of much speaking in Matthew as applying to duration. Its inference requires every long prayer to use superfluous words. -/
theorem the_objection_from_many_words_identifies_every_long_prayer_with_useless_verbosity
    {A : Type}
    (longPrayer verbose fitting : A → Prop)
    (identification : ∀ a, longPrayer a → verbose a)
    (prohibition : ∀ a, verbose a → ¬ fitting a) :
    ∀ a, longPrayer a → ¬ fitting a := fun a h => prohibition a (identification a h)

/-- II-II.83.14, arg. 2. The objection reasons from desire directed at one thing to shortness of prayer. Inferring the latter would require every prolonged petition to seek more than one thing. -/
theorem the_psalms_single_desire_restricts_the_number_of_objects_and_only_indirectly_the_duration
    {A : Type}
    (seeksOne longPetition : A → Prop)
    (prayer : A)
    (psalm : seeksOne prayer)
    (assumption : ∀ a, longPetition a → ¬ seeksOne a) :
    ¬ longPetition prayer := fun h => assumption prayer h psalm

/-- II-II.83.14, arg. 3. The objection treats the institution of the Lord’s Prayer as an exclusive boundary on expressions. That interpretation is needed to prohibit wording outside the received form. -/
theorem the_argument_from_the_lords_prayer_needs_its_form_to_set_a_limit_on_every_word_that_can_be_said
    {W : Type}
    (occursInReceivedForm permittedWording : W → Prop)
    (expression : W)
    (additional : ¬ occursInReceivedForm expression)
    (strictLimit : ∀ w, permittedWording w → occursInReceivedForm w) :
    ¬ permittedWording expression := fun h => additional (strictLimit expression h)

/-- II-II.83.14, s. c.. The two citations both impose a kind of continuity. Their joint witness supplies a precept while leaving its sense of continuity to the reply. -/
theorem luke_and_first_thessalonians_supply_the_injunction_of_perseverance_used_in_the_contrary
    {T : Type}
    (enjoinsPersistence : T → Prop)
    (luke paulineLetter : T)
    (gospel : enjoinsPersistence luke)
    (apostle : enjoinsPersistence paulineLetter)
    (texts : luke ≠ paulineLetter) :
    ∃ a b, enjoinsPersistence a ∧ enjoinsPersistence b ∧ a ≠ b := ⟨luke, paulineLetter, gospel, apostle, texts⟩

/-- II-II.83.14, ad 1. Augustine’s reply cites the prolonged prayer of Christ and the possibility of prayer in groans. An extended affection need not contain any redundant words. -/
theorem duration_of_affection_and_number_of_superfluous_words_are_separate_measures_of_prayer
    {A : Type}
    (lengthyAffection redundantSpeech : A → Prop)
    (sustainedPrayer : A)
    (long : lengthyAffection sustainedPrayer)
    (simpleWords : ¬ redundantSpeech sustainedPrayer) :
    ¬ (∀ a, lengthyAffection a → redundantSpeech a) := fun h => simpleWords (h sustainedPrayer long)

/-- II-II.83.14, ad 2. The reply distinguishes the number of things desired from the continuation of affection. A desire directed to one object at two different times provides the relevant case. -/
theorem the_same_object_can_be_desired_at_distinct_times
    {T G : Type}
    (desiredAt : T → G)
    (earlier later : T)
    (singleGood : G)
    (duration : earlier ≠ later)
    (beginning : desiredAt earlier = singleGood)
    (continuance : desiredAt later = singleGood) :
    ∃ a b, a ≠ b ∧ desiredAt a = desiredAt b := ⟨earlier, later, duration, beginning.trans continuance.symm⟩

/-- II-II.83.14, ad 3. Aquinas treats the institution as determining what to seek. Another set of words may express the same intention. -/
theorem different_words_can_express_the_same_object_set_by_the_lords_prayer
    {W G : Type}
    (intendedGood : W → G)
    (canonicalWords otherWords : W)
    (good : G)
    (words : canonicalWords ≠ otherWords)
    (received : intendedGood canonicalWords = good)
    (other : intendedGood otherWords = good) :
    canonicalWords ≠ otherWords ∧ intendedGood canonicalWords = intendedGood otherWords := ⟨words, received.trans other.symm⟩

/-- II-II.83.14, ad 4. Aquinas offers several senses of unceasing prayer. The first uses the force of a continuing desire despite an interruption of actual petition by another task. -/
theorem continuity_of_charitable_desire_can_hold_during_an_interval_given_to_a_different_duty
    {T : Type}
    (desireContinues actuallyPrays otherwiseOccupied : T → Prop)
    (moment : T)
    (disposition : ∀ t, desireContinues t)
    (duty : otherwiseOccupied moment)
    (exclusivity : ∀ t, otherwiseOccupied t → ¬ actuallyPrays t) :
    ∃ t, desireContinues t ∧ ¬ actuallyPrays t := Aquinas.PetitionAndPrayer.continuing_charitable_desire_is_compatible_with_intervals_between_prayers desireContinues actuallyPrays otherwiseOccupied moment disposition duty exclusivity

end Aquinas.VoicesAttentionAndTheDurationOfDesireDisputed
