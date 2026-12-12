import Scholasticism.Aquinas.KnowingEffectsInTheirCause

namespace Aquinas.Prima

/-- ST I. 14.7, arg. 1 Many things held habitually and considered actually. -/
theorem the_one_object_restriction_for_actual_understanding_would_force_successive_acts
    (Person Kind : Type)
    (god creature : Kind)
    (actFor : Kind → Person)
    (distinct : god ≠ creature)
    (oneObject : ∀ x y, actFor x = actFor y → x = y)
    : actFor god ≠ actFor creature := fun h => distinct (oneObject _ _ h)

/-- ST I. 14.7, arg. 2 An effect known through its cause. -/
theorem the_inference_from_knowledge_in_a_cause_requires_every_such_knowledge_to_be_discursive
    (Kind : Type)
    (effect : Kind)
    (knownInCause reachedByInference : Kind → Prop)
    (caseEffect : knownInCause effect)
    (classification : ∀ x, knownInCause x → reachedByInference x)
    : ∃ x, knownInCause x ∧ reachedByInference x := ⟨effect,caseEffect,classification _ caseEffect⟩

/-- ST I. 14.7, arg. 3 The route by which we come to know. -/
theorem knowing_created_causal_relations_more_perfectly_entails_discourse_only_if_our_route_transfers
    (Kind : Type)
    (human god : Kind)
    (knowsMore : Kind → Kind → Prop)
    (infersFromCauses : Kind → Prop)
    (ourRoute : infersFromCauses human)
    (superiority : knowsMore god human)
    (transfer : ∀ x y, knowsMore x y → infersFromCauses y → infersFromCauses x)
    : infersFromCauses god := transfer _ _ superiority ourRoute

/-- ST I. 14.7, s. c. The divine view in Augustine. -/
theorem augustines_single_view_is_incompatible_with_alternating_between_absent_objects
    (Person Kind : Type)
    (first second : Kind)
    (attends : Person → Kind → Prop)
    (divineView : Person → Prop)
    (simultaneity : ∀ t k, divineView t → attends t k)
    : ¬ (∃ t, divineView t ∧ attends t first ∧ ¬ attends t second) := fun ⟨t,h,_,n⟩ => n (simultaneity _ _ h)

/-- ST I. 14.7, co. Two senses of discursive knowledge. -/
theorem an_effect_already_seen_in_the_first_cause_is_neither_previously_unknown_nor_newly_inferred
    (Kind : Type)
    (particular : Kind)
    (effect knownInCause previouslyUnknown newlyInferred : Kind → Prop)
    (immediate : ∀ x, effect x → knownInCause x)
    (present : ∀ x, knownInCause x → ¬ previouslyUnknown x)
    (learning : ∀ x, newlyInferred x → previouslyUnknown x)
    (caseEffect : effect particular)
    : knownInCause particular ∧ ¬ previouslyUnknown particular ∧ ¬ newlyInferred particular := ⟨immediate _ caseEffect,present _ (immediate _ caseEffect),immediate_knowledge_excludes_discourse Kind effect knownInCause previouslyUnknown newlyInferred immediate present learning particular caseEffect⟩

/-- ST I. 14.7, co. Why causal discourse presupposes succession. -/
theorem an_inferential_passage_from_a_known_principle_requires_two_distinct_cognitive_stages
    (Person Kind : Type)
    (before after : Person)
    (effect : Kind)
    (knowsAt : Person → Kind → Prop)
    (ignorance : ¬ knowsAt before effect)
    (result : knowsAt after effect)
    : before ≠ after := fun h => ignorance (h ▸ result)

/-- ST I. 14.7, ad 1 A single object in itself and many things in it. -/
theorem one_act_can_include_distinct_objects_known_in_one_medium
    (Kind : Type)
    (whole left right : Kind)
    (knownInAct : Kind → Prop)
    (partOf : Kind → Kind → Prop)
    (single : knownInAct whole)
    (parts : partOf left whole ∧ partOf right whole ∧ left ≠ right)
    (grasp : ∀ x, partOf x whole → knownInAct whole → knownInAct x)
    : knownInAct left ∧ knownInAct right ∧ left ≠ right := ⟨grasp _ parts.1 single,grasp _ parts.2.1 single,parts.2.2⟩

/-- ST I. 14.7, ad 2 In the cause and from the cause. -/
theorem seeing_an_effect_in_a_cause_at_the_outset_excludes_later_discovery_from_initial_ignorance
    (Person Kind : Type)
    (cause effect : Kind)
    (knowsAt : Person → Kind → Prop)
    (seesIn : Person → Kind → Kind → Prop)
    (together : ∀ t, knowsAt t cause → seesIn t effect cause)
    (sight : ∀ t x c, seesIn t x c → knowsAt t x)
    : ¬ (∃ t, knowsAt t cause ∧ ¬ knowsAt t effect) := fun ⟨t,h,n⟩ => n (sight _ _ _ (together _ h))

/-- ST I. 14.7, ad 3 The cause of the effect and the cause of knowing. -/
theorem grasp_of_a_created_causal_connection_does_not_make_that_connection_a_cause_of_divine_knowledge
    (Kind : Type)
    (createdCause effect : Kind)
    (knownToBeCause producesNewKnowledge : Kind → Kind → Prop)
    (divineView : knownToBeCause createdCause effect)
    (noAcquisition : ¬ producesNewKnowledge createdCause effect)
    : ¬ (∀ c e, knownToBeCause c e → producesNewKnowledge c e) := fun h => noAcquisition (h _ _ divineView)

/-- ST I. 14.8, arg. 1 Origen on knowing beforehand. -/
theorem ordinary_foreknowledge_of_an_event_does_not_by_itself_make_that_knowledge_its_efficient_cause
    (Kind : Type)
    (event : Kind)
    (foreknown future madeByBareKnowledge : Kind → Prop)
    (occurs : future event)
    (foresight : ∀ x, future x → foreknown x)
    (origen : ¬ madeByBareKnowledge event)
    : foreknown event ∧ ¬ (∀ x, foreknown x → madeByBareKnowledge x) := ⟨foresight _ occurs,fun h => origen (h _ (foresight _ occurs))⟩

/-- ST I. 14.8, arg. 2 An eternal cause and the date of its effect. -/
theorem eternity_of_the_plan_requires_eternity_of_the_effect_only_if_the_effect_must_coexist_at_every_stage
    (Kind : Type)
    (planPresent effectPresent : Kind → Prop)
    (eternal : ∀ t, planPresent t)
    (simultaneous : ∀ t, planPresent t → effectPresent t)
    : ∀ t, effectPresent t := fun t => simultaneous _ (eternal _)

/-- ST I. 14.8, arg. 3 Which term supplies the measure?. -/
theorem the_priority_of_a_measured_object_excludes_productive_knowledge_only_under_a_receptive_model
    (Kind : Type)
    (house knowledge : Kind)
    (measures causes : Kind → Kind → Prop)
    (receptive : measures house knowledge)
    (asymmetry : ∀ x y, measures x y → ¬ causes y x)
    : ¬ causes knowledge house := asymmetry _ _ receptive

/-- ST I. 14.8, s. c. Augustine on spiritual and bodily creatures. -/
theorem augustines_direction_of_dependence_excludes_learning_the_creature_from_its_prior_existence
    (Kind : Type)
    (creature divineKnowledge : Kind)
    (dependsOn learnsFrom : Kind → Kind → Prop)
    (production : dependsOn creature divineKnowledge)
    (priority : ∀ x y, dependsOn x y → ¬ dependsOn y x)
    (receptive : ∀ x y, learnsFrom x y → dependsOn x y)
    : ¬ learnsFrom divineKnowledge creature := fun h => priority _ _ production (receptive _ _ h)

/-- ST I. 14.8, co. Why the artisan must intend this outcome. -/
theorem knowledge_of_opposites_needs_a_determination_of_will_to_explain_one_product
    (Kind : Type)
    (intended contrary : Kind)
    (conceived chosen : Kind → Prop)
    (alternatives : conceived intended ∧ conceived contrary)
    (decision : chosen intended ∧ ¬ chosen contrary)
    : (conceived intended ∧ chosen intended) ∧ ¬ (∀ x, conceived x → chosen x) := ⟨⟨alternatives.1,decision.1⟩,fun h => decision.2 (h _ alternatives.2)⟩

/-- ST I. 14.8, co. From the intelligible plan to this work. -/
theorem a_produced_work_has_a_known_plan_and_a_determination_of_will_under_the_artisan_account
    (Person Kind : Type)
    (work : Person)
    (effect : Person → Prop)
    (plan : Person → Kind)
    (produces chosen : Kind → Person → Prop)
    (knownForm : Kind → Prop)
    (art : ∀ x, effect x → knownForm (plan x))
    (will : ∀ x, effect x → chosen (plan x) x)
    (making : ∀ f x, knownForm f → chosen f x → produces f x)
    (writtenWork : effect work)
    : ∃ f, knownForm f ∧ chosen f work ∧ produces f work := productive_knowledge_requires_determination_by_will Person Kind effect plan produces chosen knownForm art will making work writtenWork

/-- ST I. 14.8, ad 1 Logical consequence and causal dependence. -/
theorem inference_from_a_future_event_to_its_foreknowledge_gives_no_created_cause_of_divine_knowledge
    (Kind : Type)
    (work knowledge : Kind)
    (future foreknown created : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (event : future work ∧ created work)
    (prescience : ∀ x, future x → foreknown x)
    (eternal : ¬ created knowledge)
    (dependence : ∀ x y, created x → causes x y → created y)
    : foreknown work ∧ ¬ causes work knowledge := ⟨prescience _ event.1,Lombard.a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge work knowledge created causes event.2 eternal dependence⟩

/-- ST I. 14.8, ad 2 The time specified by the eternal plan. -/
theorem an_enduring_plan_with_a_specified_beginning_need_not_have_an_always_present_work
    (Kind : Type)
    (earlier beginning : Kind)
    (planned existsAt specifiedFor : Kind → Prop)
    (distinctTimes : ¬ specifiedFor earlier ∧ specifiedFor beginning)
    (alwaysPlanned : ∀ t, planned t)
    (execution : ∀ t, existsAt t ↔ specifiedFor t)
    : (planned earlier ∧ planned beginning) ∧ ¬ existsAt earlier ∧ existsAt beginning := ⟨⟨alwaysPlanned _,alwaysPlanned _⟩,fun h => distinctTimes.1 ((execution _).1 h),(execution _).2 distinctTimes.2⟩

/-- ST I. 14.8, ad 3 The house between two kinds of knowledge. -/
theorem the_same_house_measures_observation_and_is_measured_by_the_builders_plan
    (Kind : Type)
    (plan house observation : Kind)
    (measures : Kind → Kind → Prop)
    (construction : measures plan house)
    (observationRule : measures house observation)
    (directional : ∀ x y, measures x y → ¬ measures y x)
    : measures plan house ∧ measures house observation ∧ ¬ measures house plan := ⟨construction,observationRule,directional _ _ construction⟩

end Aquinas.Prima
