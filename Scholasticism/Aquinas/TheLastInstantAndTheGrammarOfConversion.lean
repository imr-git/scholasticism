import Scholasticism.Aquinas.AppearancesTheObjectOfSightAndTheSubstantialForm

namespace Aquinas.TheLastInstantAndTheGrammarOfConversion

/-- III.75.7, arg. 1. The argument assigns a last instant to bread and a first instant to the body, then inserts an intermediate time by density. Aquinas accepts density but denies that the former endpoint exists. -/
theorem the_two_endpoint_objection_requires_there_to_be_a_last_bread_instant_as_well_as_a_first_body_instant
    {T : Type}
    (lastBread firstBody : T)
    (earlier : T → T → Prop)
    (endpoints : earlier lastBread firstBody)
    (dense : ∀ x y, earlier x y → ∃ z, earlier x z ∧ earlier z y) :
    ∃ z, earlier lastBread z ∧ earlier z firstBody := dense _ _ endpoints

/-- III.75.7, ad 1. Aquinas places bread throughout the interval before the final word and the body at its completion. Density puts a later bread-instant between any proposed last one and the endpoint. The model does not assume a discrete final predecessor. -/
theorem a_dense_order_can_have_a_first_instant_of_the_body_without_a_last_instant_of_bread
    {T : Type}
    (endTime : T)
    (earlier : T → T → Prop)
    (bread body : T → Prop)
    (endpoint : body endTime)
    (irreflexive : ¬ earlier endTime endTime)
    (breadTimes : ∀ t, bread t ↔ earlier t endTime)
    (dense : ∀ x y, earlier x y → ∃ z, earlier x z ∧ earlier z y) :
    (body endTime ∧ ¬ bread endTime) ∧ ¬ (∃ last, bread last ∧ ∀ t, bread t → ¬ earlier last t) := by
  refine ⟨⟨endpoint,fun h => irreflexive ((breadTimes _).1 h)⟩,?_⟩
  rintro ⟨last,hadBread,latest⟩
  obtain ⟨inside,later,stillBefore⟩ := dense last endTime ((breadTimes _).1 hadBread)
  exact latest inside ((breadTimes _).2 stillBefore) later

/-- III.75.7, arg. 2. The objection assigns opposite states to being made and being made already. It must take the first predicate to require nonexistence at the very time in question. -/
theorem assigning_nonexistence_to_every_instance_of_becoming_would_separate_becoming_from_completion
    {T : Type}
    (beingMade completed existsAt : T → Prop)
    (process : ∀ t, beingMade t → ¬ existsAt t)
    (resultRule : ∀ t, completed t → existsAt t) :
    ∀ t, beingMade t → ¬ completed t := fun t making done => process t making (resultRule t done)

/-- III.75.7, ad 2. In an instantaneous event, Aquinas calls it accomplished because it now exists and becoming because it previously did not. Illumination supplies the analogy. -/
theorem the_present_result_and_an_earlier_absence_can_support_becoming_and_having_been_made_at_one_endpoint
    {T : Type}
    (now before : T)
    (earlier : T → T → Prop)
    (existsAt : T → Prop)
    (prior : earlier before now)
    (absent : ¬ existsAt before)
    (actual : existsAt now) :
    existsAt now ∧ (∃ t, earlier t now ∧ ¬ existsAt t) ∧ before ≠ now := ⟨actual,⟨before,prior,absent⟩,fun h => absent (h.symm ▸ actual)⟩

/-- III.75.7, arg. 3. The objection takes the temporal extent of the instrument’s delivery as the temporal extent of its effect. The reply distinguishes completion of signification from the succession of syllables. -/
theorem the_duration_of_the_utterance_would_transfer_to_its_effect_if_every_part_of_the_speech_effected_a_corresponding_part
    {E : Type}
    (utterance : E)
    (spokenSuccessively effectsSuccessively : E → Prop)
    (speech : spokenSuccessively utterance)
    (transfer : ∀ e, spokenSuccessively e → effectsSuccessively e) :
    effectsSuccessively utterance := transfer _ speech

/-- III.75.7, ad 3. Aquinas assigns the effect to the last instant when the meaning of the utterance is complete. An earlier syllable and the completed sign therefore receive different judgments. -/
theorem a_successively_spoken_form_can_acquire_its_efficacy_only_at_the_completion_of_its_meaning
    {T : Type}
    (early finalPoint : T)
    (meaningComplete effective : T → Prop)
    (unfinished : ¬ meaningComplete early)
    (done : meaningComplete finalPoint)
    (efficacy : ∀ t, effective t ↔ meaningComplete t) :
    (¬ effective early ∧ effective finalPoint) ∧ early ≠ finalPoint := ⟨⟨fun h => unfinished ((efficacy _).1 h),(efficacy _).2 done⟩,fun h => unfinished (h.symm ▸ done)⟩

/-- III.75.7, s. c.. Infinite agency is adduced for the possibility of acting immediately. Establishing the date of this particular effect requires the separate premises about the substantial term and the absence of a subject awaiting preparation. -/
theorem the_power_to_act_at_once_excludes_the_objection_that_the_agent_must_take_time
    {A : Type}
    (god : A)
    (infinitePower canActAtOnce mustTakeTime : A → Prop)
    (giver : infinitePower god)
    (capacity : ∀ a, infinitePower a → canActAtOnce a)
    (necessity : ∀ a, mustTakeTime a → ¬ canActAtOnce a) :
    canActAtOnce god ∧ ¬ mustTakeTime god := by
  have able := capacity _ giver
  exact ⟨able,fun h => necessity _ h able⟩

/-- III.75.7, co.. Aquinas examines degree in the target form, preparation of the receiving subject and a limit in the agent. The missing common subject invokes the earlier result on progressive preparation. The enumeration is the stated warrant for ruling out delay. -/
theorem degree_of_form_preparation_of_subject_and_need_of_agent_are_three_different_grounds_of_delay
    {E : Type}
    (change : E)
    (delay degrees preparation commonSubject agentNeedsTime : E → Prop)
    (exhaustion : ∀ e, delay e → degrees e ∨ preparation e ∨ agentNeedsTime e)
    (noDegrees : ¬ degrees change)
    (noSubject : ¬ commonSubject change)
    (prepares : ∀ e, preparation e → commonSubject e)
    (agent : ¬ agentNeedsTime change) :
    ¬ delay change := by
  have noPreparation := Aquinas.Tertia.a_successive_preparation_would_require_a_persisting_subject_of_preparation E change preparation commonSubject noSubject prepares
  exact fun h => (exhaustion _ h).elim noDegrees (fun alt => alt.elim noPreparation agent)

/-- III.75.8, arg. 1. The objection equates what something is made from with the enduring subject of its becoming. Aquinas replies that from can also designate the initial term in a temporal order. -/
theorem the_inference_from_made_from_to_a_persisting_subject_requires_the_same_grammar_for_every_use_of_from
    {E : Type}
    (bread : E)
    (startingTerm persistingSubject : E → Prop)
    (grammar : ∀ x, startingTerm x → persistingSubject x)
    (noSubject : ¬ persistingSubject bread) :
    ¬ startingTerm bread := fun h => noSubject (grammar _ h)

/-- III.75.8, ad 1. Aquinas distinguishes a subject from an extreme of an order. In the example of morning and day, the temporal use of from suffices without a continuing subject designated as morning. -/
theorem morning_can_name_the_earlier_term_of_day_without_naming_a_subject_that_itself_becomes_day
    {T : Type}
    (morning day : T)
    (earlier subjectBecomes : T → T → Prop)
    (orderGiven : earlier morning day)
    (distinctRoles : ¬ subjectBecomes morning day) :
    (earlier morning day ∧ ¬ subjectBecomes morning day) ∧ ¬ (∀ x y, earlier x y → subjectBecomes x y) := ⟨⟨orderGiven,distinctRoles⟩,fun h => distinctRoles (h _ _ orderGiven)⟩

/-- III.75.8, arg. 2. The objection rules out the unqualified identity bread is the body in the present, past or future, then reads the conversion sentence as requiring precisely such identity. -/
theorem the_argument_from_becoming_to_is_requires_a_continuing_subject_of_the_later_predicate
    {C : Type}
    (altar : C)
    (converted everIdentical : C → Prop)
    (excluded : ¬ everIdentical altar)
    (syntaxRule : ∀ c, converted c → everIdentical c) :
    ¬ converted altar := fun h => excluded (syntaxRule _ h)

/-- III.75.8, ad 2. Lombard IV.11 distinguishes what was bread from bread asserted as a surviving subject. The indexed demonstrative here tracks the gift across the change. It assumes no common bread-substance. Aquinas restricts literal subject-predication accordingly. -/
theorem a_demonstrative_tracking_the_gift_across_the_change_does_not_predicate_the_body_of_still_existing_bread
    {G T : Type}
    (gift : G)
    (before after : T)
    (bread body : G → T → Prop)
    (earlier : bread gift before)
    (now : body gift after)
    (ceased : ¬ bread gift after) :
    (∃ x, bread x before ∧ body x after) ∧ ¬ (∀ x, body x after → bread x after) ∧ before ≠ after := Lombard.what_was_bread_can_be_called_the_body_after_conversion_without_predicating_body_of_remaining_bread gift before after bread body earlier now ceased

/-- III.75.8, arg. 3. The objection would suppress the word conversion because even creation is not described as nonbeing converting into being. The disputed step makes the use of the term monotonic in difficulty. -/
theorem an_argument_from_greater_difficulty_requires_a_rule_transferring_the_grammar_of_creation_to_conversion
    {E : Type}
    (creation change : E)
    (harder : E → E → Prop)
    (conversionTerm : E → Prop)
    (comparison : harder change creation)
    (creationScope : ¬ conversionTerm creation)
    (monotone : ∀ x y, harder x y → conversionTerm x → conversionTerm y) :
    ¬ conversionTerm change := fun h => creationScope (monotone _ _ comparison h)

/-- III.75.8, ad 3. Aquinas allows additional difficulties here and nevertheless assigns the word conversion by the reality of the source term passing into the other. In creation nonbeing supplies no such positive source. -/
theorem an_existent_starting_term_can_ground_the_word_conversion_even_if_another_divine_work_starts_from_nothing
    {E : Type}
    (creation rite : E)
    (positiveSource orderOfTerms passesInto : E → Prop)
    (orderGiven : orderOfTerms creation ∧ orderOfTerms rite)
    (exNihilo : ¬ positiveSource creation)
    (change : passesInto rite)
    (grammar : ∀ e, passesInto e → positiveSource e) :
    (orderOfTerms creation ∧ orderOfTerms rite) ∧ (passesInto rite ∧ ¬ passesInto creation) := ⟨orderGiven,⟨change,fun h => exNihilo (grammar _ h)⟩⟩

/-- III.75.8, arg. 4. The objection makes the former term a subject that can itself be the target. Under that principle, denying such a natural potency blocks the conversion. -/
theorem requiring_passive_potency_in_every_source_of_change_would_exclude_making_the_body_from_bread
    {E : Type}
    (rite : E)
    (passivePotency conversion : E → Prop)
    (excluded : ¬ passivePotency rite)
    (ordinary : ∀ e, conversion e → passivePotency e) :
    ¬ conversion rite := fun h => excluded (ordinary _ h)

/-- III.75.8, ad 4. Aquinas assigns passive potency to a subject. The active power of the creator and the lack of a common subject leave no passive potency of a continuing creature to supply this change. -/
theorem creative_active_power_can_account_for_a_change_in_the_absence_of_a_receptive_subject_with_a_passive_potency
    {E : Type}
    (rite : E)
    (activePower commonSubject passivePotency : E → Prop)
    (agency : activePower rite)
    (totality : ¬ commonSubject rite)
    (receptivity : ∀ e, passivePotency e → commonSubject e) :
    (activePower rite ∧ ¬ passivePotency rite) ∧ ¬ (∀ e, activePower e → passivePotency e) := by
  have absent : ¬ passivePotency rite := fun h => totality (receptivity _ h)
  exact ⟨⟨agency,absent⟩,fun h => absent (h _ agency)⟩

/-- III.75.8, s. c.. Ambrose’s consecration clause specifies when one may say that from bread the body is made. The two designations have distinct temporal indices. -/
theorem ambroses_temporal_qualification_locates_the_body_after_the_consecration_while_preserving_the_earlier_designation
    {T : Type}
    (before after : T)
    (consecrated bodyCalled : T → Prop)
    (beforeWords : ¬ consecrated before)
    (afterward : consecrated after)
    (naming : ∀ t, bodyCalled t ↔ consecrated t) :
    ¬ bodyCalled before ∧ bodyCalled after := ⟨fun h => beforeWords ((naming _).1 h),(naming _).2 afterward⟩

/-- III.75.8, co.. All three have an order of terms. Creation and the eucharistic change lack the common subject of natural change. This change and natural change have a positive starting term. These differences are enough to distinguish each pair. -/
theorem creation_natural_change_and_eucharistic_conversion_share_an_order_without_sharing_the_same_continuing_subject_or_positive_source
    {E : Type}
    (creation natural conversion : E)
    (ordered commonSubject positiveSource : E → Prop)
    (sequence : ordered creation ∧ ordered natural ∧ ordered conversion)
    (made : ¬ commonSubject creation ∧ ¬ positiveSource creation)
    (nature : commonSubject natural ∧ positiveSource natural)
    (gift : ¬ commonSubject conversion ∧ positiveSource conversion) :
    (ordered creation ∧ ordered natural ∧ ordered conversion) ∧ creation ≠ conversion ∧ natural ≠ conversion ∧ creation ≠ natural := ⟨sequence,fun h => made.2 (h.symm ▸ gift.2),fun h => gift.1 (h ▸ nature.1),fun h => made.1 (h.symm ▸ nature.1)⟩

end Aquinas.TheLastInstantAndTheGrammarOfConversion
