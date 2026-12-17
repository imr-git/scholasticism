import Scholasticism.Aquinas.HumanKnowledge
import Scholasticism.Aquinas.TheApostolicListHoseasMarriageAndTheGlossOnMercyDisputed

namespace Aquinas.TheGradingOfActsAndTheJudgmentRequiredForImputationInSleepDisputed

/-- II-II.154.3, arg. 1. The objection interprets the gloss on 1 Corinthians 6 as an inference from intensity to culpability. The two orders diverge if a stronger passion coexists with a less settled or less deliberate choice. -/
theorem strength_of_sensation_cannot_by_itself_establish_the_maximum_gravity_of_a_choice
    {A : Type}
    (strongerPassion graverChoice : A → A → Prop)
    (first second : A)
    (sensation : strongerPassion first second)
    (deliberation : ¬ graverChoice first second) :
    ¬ (∀ a b, strongerPassion a b → graverChoice a b) := fun h => deliberation (h first second sensation)

/-- II-II.154.3, arg. 2. The objector appeals to proximity to the agent and to the Pauline description of a wrong against one’s body. Aquinas assigns other goods a higher place. The argument therefore requires a universal ranking by bodily proximity. -/
theorem pauls_language_about_ones_own_body_does_not_rank_every_harm_by_bodily_proximity
    {A : Type}
    (closerToBody graverByObject : A → A → Prop)
    (first second : A)
    (proximity : closerToBody first second)
    (otherMeasure : ¬ graverByObject first second) :
    ¬ (∀ a b, closerToBody a b → graverByObject a b) := fun h => otherMeasure (h first second proximity)

/-- II-II.154.3, arg. 3. The objection treats a relation to the good of humanity and to Christ as establishing maximal gravity. A more direct injury defeats that inference even where both acts affect the same general good. -/
theorem a_wrong_with_consequences_for_a_common_good_need_not_be_the_greatest_injury_to_that_good
    {A : Type}
    (affectsCommonGood : A → Prop)
    (graver : A → A → Prop)
    (first other : A)
    (shared : affectsCommonGood first ∧ affectsCommonGood other)
    (directInjury : graver other first) :
    affectsCommonGood first ∧ ¬ (∀ a, affectsCommonGood a → ¬ graver a first) := ⟨shared.1,fun h => h other shared.2 directInjury⟩

/-- II-II.154.3, s. c.. The contrary invokes Gregory’s ranking of kinds. On its stated terms a graver spiritual wrong suffices to refute the absolute superlative in the question. -/
theorem gregorys_comparison_of_spiritual_and_bodily_faults_supplies_a_counterexample_to_an_absolute_superlative
    {A : Type}
    (spiritual bodily : A → Prop)
    (graver : A → A → Prop)
    (first second : A)
    (classes : spiritual first ∧ bodily second)
    (gregory : ∀ a b, spiritual a → bodily b → graver a b) :
    ¬ (∀ a, ¬ graver a second) := fun h => h first (gregory first second classes.1 classes.2)

/-- II-II.154.3, ad 1. Aquinas distinguishes sensory appetite from intensity in the will. The prior doctrine of the order of passion to choice yields mitigation where control is diminished and evidence of intensity where passion manifests a settled choice. -/
theorem antecedent_sensory_pressure_and_the_intensity_of_a_deliberately_chosen_end_have_different_bearings_on_culpability
    {A : Type}
    (diminishes manifests mitigates indicates : A → Prop)
    (earlier later : A)
    (pressure : diminishes earlier)
    (volition : manifests later)
    (control : ∀ a, diminishes a → mitigates a)
    (expression : ∀ a, manifests a → indicates a) :
    mitigates earlier ∧ indicates later := Aquinas.MoralWeakness.the_order_of_passion_to_choice_changes_its_significance diminishes manifests mitigates indicates earlier later pressure volition control expression

/-- II-II.154.3, ad 2. Aquinas reads the description of the body in 1 Corinthians 6 as specifying a ground of wrong. His comparison assigns a higher degree to an act that more radically opposes reason, given his measure of gravity. -/
theorem a_wrong_against_the_body_is_not_maximal_if_there_is_an_act_more_radically_opposed_to_reason
    {A : Type}
    (againstOwnBody : A → Prop)
    (opposesReasonMore graver : A → A → Prop)
    (bodilyWrong other : A)
    (paul : againstOwnBody bodilyWrong)
    (comparison : opposesReasonMore other bodilyWrong)
    (measure : ∀ a b, opposesReasonMore a b → graver a b) :
    againstOwnBody bodilyWrong ∧ graver other bodilyWrong := ⟨paul,measure other bodilyWrong comparison⟩

/-- II-II.154.3, ad 3. Aquinas expressly ranks the death of an existing human being above a wrong he relates to a prospective child. He also distinguishes direct offense against God from an offense so described by consequence. The earlier comparative result composes his stated rankings. -/
theorem the_comparison_with_homicide_and_injury_to_property_depends_on_aquinass_ranking_of_the_goods_at_stake
    {A : Type}
    (graver : A → A → Prop)
    (propertyWrong sexualWrong homicide : A)
    (first : graver sexualWrong propertyWrong)
    (second : graver homicide sexualWrong)
    (transitive : ∀ a b c, graver a b → graver b c → graver a c) :
    graver homicide propertyWrong := Aquinas.KindsAndObjectsOfSexualWrong.rankings_by_kind_depend_on_the_order_of_the_goods_harmed graver propertyWrong sexualWrong homicide first second transitive

/-- II-II.154.4, arg. 1. The objector notices that the subsequent warning does not repeat every expression in the first list. A term covered through its relation to something repeated can be absent as an independent entry without entailing approval. -/
theorem an_omission_from_the_repeated_warning_in_ephesians_does_not_establish_unconditional_permission
    {W : Type}
    (repeated coveredByWarning : W → Prop)
    (word : W)
    (omission : ¬ repeated word)
    (dependent : coveredByWarning word) :
    ¬ (∀ w, ¬ repeated w → ¬ coveredByWarning w) := fun h => h word omission dependent

/-- II-II.154.4, arg. 2. The objection considers the outward gesture as an immediate cause of the effect cited in article 2. The response concerns an end chosen by the agent, which can be morally relevant even when the outward movement has no such immediate effect. -/
theorem the_absence_of_a_direct_effect_on_children_leaves_open_the_kind_of_intention_a_gesture_expresses
    {A : Type}
    (directlyImpairsWelfare expressesChosenEnd : A → Prop)
    (gesture : A)
    (outward : ¬ directlyImpairsWelfare gesture)
    (intent : expressesChosenEnd gesture) :
    ¬ (∀ a, expressesChosenEnd a → directlyImpairsWelfare a) := fun h => outward (h gesture intent)

/-- II-II.154.4, arg. 3. The objector supplies an example that Aquinas accepts under the comparison by outward kind. A custom or a reasonable need can account for a gesture without the disputed intention. -/
theorem a_greeting_with_an_innocent_social_purpose_is_a_counterexample_to_condemning_the_gesture_in_its_own_kind
    {A : Type}
    (gesture customary intention : A → Prop)
    (greeting : A)
    (outward : gesture greeting)
    (endOfAct : customary greeting)
    (noIntent : ¬ intention greeting) :
    ∃ a, gesture a ∧ customary a ∧ ¬ intention a := Aquinas.KindsAndObjectsOfSexualWrong.a_gesture_in_itself_can_have_an_innocent_social_purpose gesture customary intention greeting outward endOfAct noIntent

/-- II-II.154.4, s. c. 1. The first contrary invokes Matthew 5. The earlier distinction between mere sensation and deliberate consent is essential. On Aquinas’s premise that the chosen object is grave, deliberate consent to its enjoyment gives the consequence argued for. -/
theorem aquinass_reading_of_adultery_in_the_heart_requires_voluntary_assent_to_the_disputed_end
    {A : Type}
    (assents conforms grave : A → Prop)
    (act : A)
    (matthewReading : assents act)
    (objectOfChoice : ∀ a, assents a → conforms a)
    (authorRule : ∀ a, conforms a → grave a) :
    grave act := Aquinas.MoralSinSubject.consent_to_delight_can_conform_the_will_to_its_object assents conforms grave act matthewReading objectOfChoice authorRule

/-- II-II.154.4, s. c. 2. The second contrary cites Cyprian’s letter to Pomponius. Its criticism of conduct under the description given there yields a judgment of that instance, leaving other purposes and circumstances for the same outward kind open. -/
theorem cyprians_rebuke_in_a_particular_context_requires_the_interpretation_of_the_end_and_circumstances
    {A : Type}
    (condemnedInContext gesture : A → Prop)
    (criticized innocent : A)
    (letter : gesture criticized ∧ condemnedInContext criticized)
    (greeting : gesture innocent ∧ ¬ condemnedInContext innocent) :
    (∃ a, gesture a ∧ condemnedInContext a) ∧ ¬ (∀ a, gesture a → condemnedInContext a) := ⟨⟨criticized,letter⟩,fun h => greeting.2 (h innocent greeting.1)⟩

/-- II-II.154.4, ad 1. The reply reads the omitted items as relevant to the warning only by their ordering to an end already named. Coverage of the named end plus the stated relation can account for the omission. -/
theorem dependent_items_in_the_first_pauline_list_can_be_covered_by_an_item_repeated_in_the_warning
    {W : Type}
    (named covered : W → Prop)
    (orderedTo : W → W → Prop)
    (item endWord : W)
    (warning : named endWord)
    (concern : orderedTo item endWord)
    (interpretation : ∀ x y, orderedTo x y → named y → covered x) :
    covered item := interpretation item endWord concern warning

/-- II-II.154.4, ad 2. Aquinas grants the absence of a direct harm to upbringing from the outward act. He applies his earlier account of consent only where the act voluntarily seeks the enjoyment of what he has classified as grave. -/
theorem aquinas_locates_the_claim_of_gravity_in_the_intentionally_sought_object_of_enjoyment
    {A : Type}
    (directlyHarms assents conforms grave : A → Prop)
    (act : A)
    (outward : ¬ directlyHarms act)
    (intention : assents act)
    (objectOfChoice : ∀ a, assents a → conforms a)
    (authorRule : ∀ a, conforms a → grave a) :
    ¬ directlyHarms act ∧ grave act := ⟨outward,Aquinas.MoralSinSubject.consent_to_delight_can_conform_the_will_to_its_object assents conforms grave act intention objectOfChoice authorRule⟩

/-- II-II.154.4, ad 3. Aquinas accepts the narrow conclusion. A socially fitting greeting supplies a witness, and it blocks a rule assigning the disputed intention to every gesture of the kind. -/
theorem the_objectors_conclusion_about_the_outward_kind_is_compatible_with_distinct_evaluations_of_particular_choices
    {A : Type}
    (gesture fitting chosenEnd : A → Prop)
    (greeting : A)
    (outward : gesture greeting)
    (custom : fitting greeting)
    (innocent : ¬ chosenEnd greeting) :
    ¬ (∀ a, gesture a → fitting a → chosenEnd a) := fun h => innocent (h greeting outward custom)

/-- II-II.154.5, arg. 1. The objection appeals to Solomon’s request for wisdom in Kings and Chronicles. A dream can manifest a desire already present without a new act of merit attributable to the sleeping event. -/
theorem solomons_dream_establishes_fresh_merit_in_sleep_only_if_a_sign_of_an_earlier_desire_is_a_new_meritorious_act
    {A : Type}
    (showsPreviousDesire newlyMeritorious : A → Prop)
    (dream : A)
    (narrative : showsPreviousDesire dream)
    (reading : ¬ newlyMeritorious dream) :
    ¬ (∀ a, showsPreviousDesire a → newlyMeritorious a) := fun h => reading (h dream narrative)

/-- II-II.154.5, arg. 2. The objection describes choosing or reasoning in dreams. Aquinas distinguishes the appearance of such activity from complete judgment with access to sensible things. One can therefore use a mental likeness without that complete judgment. -/
theorem the_experience_of_reasoning_in_a_dream_does_not_alone_establish_the_free_judgment_needed_for_imputation
    {E : Type}
    (seemingReason freeJudgment : E → Prop)
    (dream : E)
    (appearance : seemingReason dream)
    (suspension : ¬ freeJudgment dream) :
    ¬ (∀ e, seemingReason e → freeJudgment e) := fun h => suspension (h dream appearance)

/-- II-II.154.5, arg. 3. The objector takes Job 33 on instruction during sleep as evidence for culpability during sleep. Aquinas distinguishes reception of an instruction from freely judging and acting while it is received. -/
theorem instruction_in_jobs_dream_passage_need_not_imply_a_new_culpable_choice_while_the_person_sleeps
    {E : Type}
    (receivesInstruction freeJudgment : E → Prop)
    (dream : E)
    (job : receivesInstruction dream)
    (limitation : ¬ freeJudgment dream) :
    ¬ (∀ e, receivesInstruction e → freeJudgment e) := fun h => limitation (h dream job)

/-- II-II.154.5, s. c.. Augustine compares imagining a matter in discourse and its bodily accompaniment in a dream. In the case Aquinas describes, the absence of free judgment bars personal fault in that event. Any earlier voluntary choice requires its own assessment. -/
theorem augustines_account_of_a_dream_image_and_its_involuntary_bodily_effect_excludes_fault_in_the_sleeping_event_itself
    {A : Type}
    (sleeping free imputable : A → Prop)
    (event : A)
    (sleep : sleeping event)
    (suspension : ∀ a, sleeping a → ¬ free a)
    (agency : ∀ a, imputable a → free a) :
    ¬ imputable event := Aquinas.KindsAndObjectsOfSexualWrong.absence_of_free_judgment_in_sleep_blocks_attribution_of_the_sleeping_event_itself sleeping free imputable event sleep suspension agency

/-- II-II.154.5, ad 1. On Augustine’s reading the desire for wisdom preceded the dream. The narrative can supply evidence about the value of that desire through the sign it reports. A relation of signification does not identify the two episodes. -/
theorem solomons_request_can_signify_a_prior_good_desire_without_making_sleep_the_occasion_of_new_merit
    {E : Type}
    (signifies : E → E → Prop)
    (meritorious : E → Prop)
    (dream wakingDesire : E)
    (sign : signifies dream wakingDesire)
    (evaluation : meritorious wakingDesire)
    (sleeping : ¬ meritorious dream) :
    signifies dream wakingDesire ∧ dream ≠ wakingDesire := ⟨sign,fun h => sleeping (h ▸ evaluation)⟩

/-- II-II.154.5, ad 2. Aquinas explicitly cites the Prima Pars. He bases his conclusion on the need to compare the mental image with sensible reality and on the suspension of that access in the dream under consideration. -/
theorem limited_sensory_access_during_sleep_blocks_complete_judgment_under_the_prima_pars_account
    {E : Type}
    (complete compares senses : E → Prop)
    (dream : E)
    (standard : ∀ e, complete e → compares e)
    (external : ∀ e, compares e → senses e)
    (suspension : ¬ senses dream) :
    ¬ complete dream := Aquinas.Prima.suspension_of_sense_limits_complete_judgment E dream complete compares senses standard external suspension

/-- II-II.154.5, ad 3. Aquinas distinguishes apprehension from judgment. He considers retained images and a divine or angelic communication as possible sources of a presentation. The proof allows an apprehension under his stated cognitive limits without inferring the source or authenticity of a particular dream. -/
theorem the_mind_can_receive_a_new_presentation_in_sleep_even_where_complete_judgment_is_unavailable
    {E : Type}
    (apprehends complete compares senses : E → Prop)
    (dream : E)
    (presentation : apprehends dream)
    (standard : ∀ e, complete e → compares e)
    (test : ∀ e, compares e → senses e)
    (suspension : ¬ senses dream) :
    apprehends dream ∧ ¬ complete dream := ⟨presentation,Aquinas.Prima.suspension_of_sense_limits_complete_judgment E dream complete compares senses standard test suspension⟩

end Aquinas.TheGradingOfActsAndTheJudgmentRequiredForImputationInSleepDisputed
