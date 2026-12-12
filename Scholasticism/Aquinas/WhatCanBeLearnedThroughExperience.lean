import Scholasticism.Aquinas.InfusedAndAcquiredKnowledge

namespace Aquinas.WhatCanBeLearnedThroughExperience

/-- III.12.1, arg. 1. The opening objection reads learning through experience as experiencing every object individually. A single unexperienced object then refutes the universal. -/
theorem an_unexperienced_object_escapes_acquired_knowledge_if_each_object_must_itself_have_been_experienced
    {O : Type}
    (experienced acquired : O → Prop)
    (omission : ∃ x, ¬ experienced x)
    (necessity : ∀ x, acquired x → experienced x) :
    ¬ (∀ x, acquired x) := fun all => omission.elim fun x absent => absent (necessity x (all x))

/-- III.12.1, ad 1. Experience of the thing itself is one route. Aquinas also gives inference to effects from causes, to causes from effects, and through likeness or contrariety. This is the first of those routes. -/
theorem an_unexperienced_effect_can_be_known_by_reason_from_an_experienced_cause
    {O : Type}
    (cause effect : O)
    (experienced known : O → Prop)
    (derives : O → O → Prop)
    (encounter : experienced cause)
    (unseen : ¬ experienced effect)
    (relation : derives cause effect)
    (reasoning : ∀ x y, experienced x → derives x y → known y) :
    (known effect ∧ ¬ experienced effect) ∧ ¬ (∀ x, known x → experienced x) := by
  have h := reasoning cause effect encounter relation
  exact ⟨⟨h,unseen⟩,fun all => unseen (all effect h)⟩

/-- III.12.1, arg. 2. The second objection specifically asks whether every sensible object was presented to Christ’s bodily senses. Its conclusion requires that direct presentation for each object known. -/
theorem lack_of_direct_sensation_refutes_universal_acquired_knowledge_on_an_object_by_object_sensation_rule
    {O : Type}
    (sensible presented acquired : O → Prop)
    (unseen : ∃ x, sensible x ∧ ¬ presented x)
    (rule : ∀ x, acquired x → presented x) :
    ∃ x, sensible x ∧ ¬ acquired x := by
  obtain ⟨x,s,h⟩ := unseen
  exact ⟨x,s,fun a => h (rule x a)⟩

/-- III.12.1, ad 2. Aquinas uses a celestial body, its powers and their effects below as an example of mediate knowledge. The historical physical inference is stated conditionally. -/
theorem perceiving_a_celestial_body_can_give_knowledge_of_an_unseen_terrestrial_effect_on_the_assumed_causal_account
    {B E : Type}
    (sky : B)
    (outcome : E)
    (seen knowsPower : B → Prop)
    (produces : B → E → Prop)
    (known sensed : E → Prop)
    (observation : seen sky)
    (power : ∀ b, seen b → knowsPower b)
    (effect : produces sky outcome)
    (connection : ∀ b e, knowsPower b → produces b e → known e)
    (beyondSight : ¬ sensed outcome) :
    known outcome ∧ ¬ sensed outcome := ⟨connection sky outcome (power sky observation) effect,beyondSight⟩

/-- III.12.1, arg. 3. The objection measures knowledge solely by knowables and assumes the same unrestricted all for each mode. The article distinguishes both ranges and means. -/
theorem unrestricted_equality_of_objects_would_collapse_acquired_and_infused_grades_if_range_settled_quantity
    {O : Type}
    (infused acquired : O → Prop)
    (equalKnowledge : Prop)
    (full : ∀ x, infused x)
    (difference : ¬ equalKnowledge)
    (measurement : (∀ x, acquired x ↔ infused x) → equalKnowledge) :
    ¬ (∀ x, acquired x) := fun all => difference (measurement fun x => ⟨fun _ => full x,fun _ => all x⟩)

/-- III.12.1, s. c.. The maxim about perfection and addition works only with a specified range. Omitting an attainable perfection would leave a possible addition to that mode of knowing. -/
theorem perfection_excludes_a_missing_addition_within_the_scope_proper_to_acquired_knowledge
    {O : Type}
    (inRange acquired : O → Prop)
    (addable : Prop)
    (perfect : ¬ addable)
    (deficit : ∀ x, inRange x → ¬ acquired x → addable) :
    ∀ x, inRange x → acquired x := by
  intro x r
  apply Classical.byContradiction
  intro h
  exact perfect (deficit x r h)

/-- III.12.2, arg. 1. The objection compares the all of each mode at its perfection, then infers the same absence of growth. The temporal comparison is an additional premise. -/
theorem stable_fullness_of_infused_knowledge_transfers_to_acquired_knowledge_only_if_their_temporal_modes_are_alike
    {K : Type}
    (infused acquired : K)
    (fulfillsRange grows : K → Prop)
    (scope : fulfillsRange infused ∧ fulfillsRange acquired)
    (fixed : ¬ grows infused)
    (parity : ∀ a b, fulfillsRange a → fulfillsRange b → grows b → grows a) :
    ¬ grows acquired := fun g => fixed (parity infused acquired scope.1 scope.2 g)

/-- III.12.2, arg. 2. The objection takes the reading of perfection to be unrestricted in time. The answer measures the earlier stage by the due of that time. -/
theorem growth_is_excluded_if_every_lack_of_a_later_attainment_is_present_imperfection
    (grows admitsAddition presentlyImperfect : Prop)
    (progress : grows → admitsAddition)
    (measure : admitsAddition → presentlyImperfect)
    (completeness : ¬ presentlyImperfect) :
    ¬ grows := fun h => completeness (measure (progress h))

/-- III.12.2, ad 2. The same acquired habit may have all that is due at each time and yet have more at maturity. The distinction is exhibited by an item first due at the later time. -/
theorem being_complete_for_each_age_is_compatible_with_a_later_addition_to_acquired_knowledge
    {T O : Type}
    (earlier later : T)
    (item : O)
    (due acquired : T → O → Prop)
    (properTime : ∀ t x, due t x → acquired t x)
    (maturity : due later item)
    (earlierLimit : ¬ acquired earlier item) :
    (acquired later item ∧ ¬ acquired earlier item) ∧ ¬ (∀ t u x, acquired t x → acquired u x) := by
  have h := properTime later item maturity
  exact ⟨⟨h,earlierLimit⟩,fun all => earlierLimit (all later earlier item h)⟩

/-- III.12.2, arg. 3. The warning is invoked against any increase. It reaches the disputed acquired knowledge only if its growth falls within the condemned attribution. -/
theorem damascenes_reverence_for_the_union_excludes_an_unrestricted_growth_claim_on_the_objectors_reading
    (acquiredGrowth prohibitedAddition reveresUnion : Prop)
    (extension : acquiredGrowth → prohibitedAddition)
    (warning : prohibitedAddition → ¬ reveresUnion)
    (reverence : reveresUnion) :
    ¬ acquiredGrowth := fun h => warning (extension h) reverence

/-- III.12.2, ad 3. The reply limits Damascene’s warning particularly to knowledge arising from union. Natural abstraction can supply a further form in another mode while the infused repertoire stays fixed. -/
theorem adding_a_species_by_natural_abstraction_can_leave_every_infused_species_unchanged
    {O : Type}
    (item : O)
    (before after infusedBefore infusedAfter : O → Prop)
    (addition : after item ∧ ¬ before item)
    (fixed : ∀ x, infusedBefore x ↔ infusedAfter x) :
    (∃ x, after x ∧ ¬ before x) ∧ ¬ (∃ x, infusedAfter x ∧ ¬ infusedBefore x) := ⟨⟨item,addition⟩,fun ⟨x,h,n⟩ => n ((fixed x).2 h)⟩

/-- III.12.2, s. c.. Luke attributes progress in wisdom. Ambrose interprets it of human wisdom. Aquinas identifies the properly human mode of acquisition by reference to the active intellect. -/
theorem the_progress_in_luke_is_referred_to_acquired_knowledge_by_ambroses_human_wisdom_and_the_action_of_the_agent_intellect
    {K : Type}
    (wisdom : K)
    (progresses human byAbstraction : K → Prop)
    (luke : progresses wisdom)
    (ambrose : human wisdom)
    (properMode : ∀ k, human k → byAbstraction k) :
    ∃ k, progresses k ∧ byAbstraction k := ⟨wisdom,luke,properMode wisdom ambrose⟩

/-- III.12.3, arg. 1. Luke 2 gives the observed exchange. Inferring a teacher from it requires treating the speaker’s two activities as signs of learning from those addressed. -/
theorem the_dialogue_in_the_temple_implies_learning_if_the_roles_of_questioner_and_answerer_always_belong_to_a_pupil
    {P : Type}
    (jesus doctors : P)
    (asks answers learnsFrom : P → P → Prop)
    (luke : asks jesus doctors ∧ answers jesus doctors)
    (inference : ∀ p q, asks p q → answers p q → learnsFrom p q) :
    learnsFrom jesus doctors := inference jesus doctors luke.1 luke.2

/-- III.12.3, arg. 2. The objection contrasts actual intelligibles in a human teacher with potential intelligibles in sensible objects. It proposes instruction as a superior way of receiving knowledge. -/
theorem the_preference_for_teaching_over_sensation_depends_on_treating_the_teachers_actual_forms_as_the_learners_immediate_source
    {M : Type}
    (instruction sensation : M)
    (moreExcellent : M → M → Prop)
    (available : M → Prop)
    (comparison : moreExcellent instruction sensation)
    (experienced : available sensation)
    (transfer : ∀ x y, moreExcellent x y → available y → available x) :
    available instruction := transfer instruction sensation comparison experienced

/-- III.12.3, ad 2. The pupil meets the speaker’s voice as a sensible sign of an inward conception. Created things can disclose divine wisdom through sensible signs as well. In both cases the identity of the source differs from that of the sign. -/
theorem spoken_words_and_created_things_can_both_mediate_knowledge_as_sensible_signs
    {S P : Type}
    (word creature : S)
    (teacher god : P)
    (sensible : S → Prop)
    (signifies : S → P → Prop)
    (accessesThrough : P → S → Prop)
    (speech : sensible word ∧ signifies word teacher)
    (works : sensible creature ∧ signifies creature god)
    (mediation : ∀ s p, sensible s → signifies s p → accessesThrough p s)
    (distinct : teacher ≠ god) :
    (accessesThrough teacher word ∧ accessesThrough god creature) ∧ teacher ≠ god := ⟨⟨mediation word teacher speech.1 speech.2,mediation creature god works.1 works.2⟩,distinct⟩

/-- III.12.3, arg. 3. Successive acquisition gives an earlier unknown. To make it an opportunity to learn from another requires hearing intelligible speech at that time concerning that item. -/
theorem being_yet_to_learn_something_and_hearing_it_meaningfully_together_supply_the_occasion_to_learn_from_another
    {T O : Type}
    (early : T)
    (item : O)
    (knows hears canLearn : T → O → Prop)
    (immature : ¬ knows early item)
    (instruction : hears early item)
    (rule : ∀ t x, hears t x → ¬ knows t x → canLearn t x) :
    canLearn early item := rule early item instruction immature

/-- III.12.3, ad 3. The reply coordinates the time fit for hearing an instructional discourse with the time fit for discovery. The objection cannot join an earlier lack to a later hearing without a further premise. -/
theorem hearing_words_only_at_an_age_fit_for_discovery_blocks_the_inference_to_an_earlier_lesson
    {T : Type}
    (hears fitToDiscover earlierThanFit : T → Prop)
    (fitting : ∀ t, hears t → fitToDiscover t)
    (age : ∀ t, earlierThanFit t → ¬ fitToDiscover t) :
    ¬ (∃ t, earlierThanFit t ∧ hears t) := fun ⟨t,early,heard⟩ => age t early (fitting t heard)

/-- III.12.3, s. c.. Isaiah is read as constituting Christ the witness and teacher of peoples. The theological principle concerns the first teacher in this order. It allows the observed dialogue without requiring dependence on another human master. -/
theorem the_teacher_constituted_for_all_nations_need_not_depend_on_a_human_teacher_when_he_questions_others
    {P : Type}
    (christ : P)
    (first asks witness : P → Prop)
    (learnsFrom : P → P → Prop)
    (isaiah : witness christ ∧ first christ)
    (unmoved : ∀ p, first p → ∀ q, ¬ learnsFrom p q)
    (dialogue : asks christ) :
    (witness christ ∧ asks christ) ∧ ¬ (∀ p, asks p → ∃ q, learnsFrom p q) := by
  have useOfQuestion := Aquinas.InfusedAndAcquiredKnowledge.the_first_teacher_and_his_questions christ first asks learnsFrom isaiah.2 unmoved dialogue
  exact ⟨⟨isaiah.1,useOfQuestion.1⟩,useOfQuestion.2⟩

/-- III.12.4, arg. 1. Luke reports an angel strengthening Christ. Job describes speech by a teacher supporting others. The transfer of this pattern to every strengthening is an additional rule. -/
theorem jobs_description_of_instructive_encouragement_entails_angelic_teaching_if_it_applies_to_every_strengthening
    {P : Type}
    (angel christ : P)
    (strengthens teaches : P → P → Prop)
    (luke : strengthens angel christ)
    (generalization : ∀ p q, strengthens p q → teaches p q) :
    teaches angel christ := generalization angel christ luke

/-- III.12.4, arg. 2. The objection applies a general hierarchy of teaching to the angelic arrangements in the Incarnation. The reply asks who actually receives the angelic message. -/
theorem the_angelic_order_in_dionysius_counts_as_instruction_only_if_it_is_addressed_to_christ_himself
    {P E : Type}
    (jesus : P)
    (arrangement : E)
    (byAngel : E → Prop)
    (addressedTo instructs : E → P → Prop)
    (dionysius : byAngel arrangement)
    (inwardReading : addressedTo arrangement jesus)
    (hierarchy : ∀ e p, byAngel e → addressedTo e p → instructs e p) :
    instructs arrangement jesus := hierarchy arrangement jesus dionysius inwardReading

/-- III.12.4, ad 2. The journeys to Egypt and back are events concerning Jesus. Joseph receives the angelic announcement. Distinguishing reference from addressee preserves Dionysius’s example. -/
theorem instructing_joseph_about_the_childs_journey_does_not_make_the_child_the_addressee_of_the_instruction
    {P E : Type}
    (joseph jesus : P)
    (journey : E)
    (recipient concerns : E → P)
    (angelic : E → Prop)
    (message : angelic journey)
    (addressed : recipient journey = joseph)
    (child : concerns journey = jesus)
    (distinct : joseph ≠ jesus) :
    (angelic journey ∧ concerns journey = jesus) ∧ recipient journey ≠ jesus := ⟨⟨message,child⟩,fun h => distinct (addressed.symm.trans h)⟩

/-- III.12.4, arg. 3. The objection uses bodily susceptibility to summer heat and winter cold as an analogy. To infer illumination by angels requires a rule relating operations of the two hierarchies. -/
theorem heat_and_cold_would_imply_angelic_illumination_only_if_the_bodily_hierarchy_transfers_to_mental_influence
    (heat cold receivesAngelicLight : Prop)
    (seasonal : heat ∧ cold)
    (analogy : heat → cold → receivesAngelicLight) :
    receivesAngelicLight := analogy seasonal.1 seasonal.2

/-- III.12.4, ad 3. The reply qualifies the assumption by distinguishing the passible body from the soul perfect in knowledge and grace. Susceptibility of the body is compatible with intellectual independence from angelic teachers. -/
theorem bodily_passibility_and_a_soul_perfected_in_knowledge_can_have_different_relations_to_created_influences
    {E : Type}
    (cognition : E)
    (knows experience infused angelic : E → Prop)
    (affectedByHeat : Prop)
    (passible : affectedByHeat)
    (intellectual : knows cognition)
    (ways : ∀ e, knows e → experience e ∨ infused e)
    (abstraction : ∀ e, experience e → ¬ angelic e)
    (immediate : ∀ e, infused e → ¬ angelic e) :
    (affectedByHeat ∧ ¬ angelic cognition) ∧ ¬ (affectedByHeat → angelic cognition) := by
  have h := Aquinas.InfusedAndAcquiredKnowledge.ministration_does_not_entail_angelic_instruction knows experience infused angelic ways abstraction immediate cognition intellectual
  exact ⟨⟨passible,h⟩,fun all => h (all passible)⟩

/-- III.12.4, s. c.. Dionysius describes the highest angels learning immediately from Jesus of his divine work for us. A reversal within the same relation is excluded on the asymmetry assumed here. -/
theorem the_highest_angels_questioning_jesus_identifies_them_as_pupils_in_the_order_of_divine_operation
    {P : Type}
    (jesus angel : P)
    (teaches : P → P → Prop)
    (asks : P → P → Prop)
    (question : asks angel jesus)
    (revelation : ∀ p, asks p jesus → teaches jesus p)
    (order : ∀ p q, teaches p q → ¬ teaches q p) :
    teaches jesus angel ∧ ¬ teaches angel jesus := by
  have h := revelation angel question
  exact ⟨h,order jesus angel h⟩

end Aquinas.WhatCanBeLearnedThroughExperience
