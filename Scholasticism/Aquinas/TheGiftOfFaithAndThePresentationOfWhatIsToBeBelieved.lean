import Scholasticism.Aquinas.VisibleWondersTheStoneAndTheScopeOfCreatedPower

namespace Aquinas.Prima

/-- ST I. 111.1, arg. 1 The first light of initiation. -/
theorem the_divine_gift_in_baptism_does_not_assign_the_infusing_of_faith_to_everyone_who_helps_to_make_a_truth_known
    (Agent Truth : Type)
    (god teacher pupil : Agent)
    (article : Truth)
    (teaches : Agent → Agent → Truth → Prop)
    (grants : Agent → Agent → Prop)
    (knows : Agent → Truth → Prop)
    (lesson : teaches teacher pupil article)
    (learning : ∀ a b t, teaches a b t → knows b t)
    (divine : ∀ a p, grants a p → a = god)
    (unlike : teacher ≠ god)
    (gift : grants god pupil)
    : (grants god pupil ∧ knows pupil article ∧ ¬ grants teacher pupil) ∧ ¬ (∀ a b t, teaches a b t → grants a b) := by
  have old := strengthening_a_received_light_and_showing_a_truth_that_concerns_grace_do_not_confer_grace_on_the_learner Agent Truth god teacher pupil article teaches grants knows lesson learning divine unlike
  exact ⟨⟨gift,old.1⟩,old.2⟩

/-- ST I. 111.1, arg. 2 Romans 1 and the maker known through the work. -/
theorem a_visible_work_can_disclose_an_invisible_maker_without_picturing_that_maker_or_identifying_the_one_who_assists_the_inference
    (Object Image Agent : Type)
    (work maker : Object)
    (image : Image)
    (helper : Agent)
    (depicts : Image → Object → Prop)
    (fromEffect : Object → Object → Prop)
    (supports : Image → Object → Prop)
    (canAid : Agent → Image → Prop)
    (seen : depicts image work)
    (dependence : fromEffect work maker)
    (bridge : ∀ i e c, depicts i e → fromEffect e c → supports i c)
    (invisible : ∀ i, ¬ depicts i maker)
    (help : canAid helper image)
    : (supports image maker ∧ ¬ depicts image maker ∧ canAid helper image) ∧ ¬ (∀ i x, supports i x → depicts i x) := by
  have h := an_image_of_a_sensible_effect_can_support_thinking_of_its_cause_without_picturing_the_cause Object Image work maker image depicts fromEffect supports seen dependence bridge invisible
  exact ⟨⟨h.1.1,h.1.2,help⟩,h.2⟩

/-- ST I. 111.1, arg. 3 The proposed test by introspection. -/
theorem ignorance_of_a_teacher_would_exclude_illumination_only_if_every_learner_could_identify_the_agent
    (Person Truth : Type)
    (pupil teacher : Person)
    (claim : Truth)
    (sees : Person → Truth → Prop)
    (assisted knowsSource : Person → Person → Prop)
    (objectKnown : sees pupil claim)
    (receives : assisted pupil teacher)
    (unknown : ¬ knowsSource pupil teacher)
    : (sees pupil claim ∧ assisted pupil teacher) ∧ ¬ (∀ p a, assisted p a → knowsSource p a) := by
  exact ⟨⟨objectKnown,receives⟩,fun f => unknown (f _ _ receives)⟩

/-- ST I. 111.1, s. c. A disclosed command as an instance. -/
theorem the_law_mediated_by_angels_supplies_an_instance_of_human_illumination_when_the_instruction_manifests_a_divine_truth
    (Agent Truth : Type)
    (messenger hearer : Agent)
    (law : Truth)
    (discloses enlightens : Agent → Agent → Truth → Prop)
    (practical : Truth → Prop)
    (witness : discloses messenger hearer law)
    (ordinance : practical law)
    (manifest : ∀ a b t, discloses a b t → enlightens a b t)
    : (enlightens messenger hearer law ∧ practical law) ∧ (∃ a b t, practical t ∧ enlightens a b t) := by
  have h := manifest _ _ _ witness
  exact ⟨⟨h,ordinance⟩,⟨messenger,hearer,law,ordinance,h⟩⟩

/-- ST I. 111.1, co. Two operations in one lesson. -/
theorem the_capacity_needed_for_an_intelligible_lesson_can_be_strengthened_while_its_content_is_given_to_a_human_under_a_sensible_likeness
    (Agent Truth : Type)
    (teacher pupil : Agent)
    (lesson : Truth)
    (turns strengthens : Agent → Agent → Prop)
    (adapts : Agent → Truth → Prop)
    (suited receives : Truth → Agent → Prop)
    (knows : Agent → Truth → Prop)
    (inLikeness : Truth → Agent → Prop)
    (attention : turns teacher pupil)
    (strength : ∀ a b, turns a b → strengthens a b)
    (articulation : adapts teacher lesson)
    (adapted : ∀ t, adapts teacher t → suited t pupil)
    (offered : receives lesson pupil)
    (learn : ∀ t p, suited t p → receives t p → knows p t)
    (embodied : ∀ t, suited t pupil → inLikeness t pupil)
    : (strengthens teacher pupil ∧ knows pupil lesson) ∧ inLikeness lesson pupil := by
  have h := a_higher_teacher_can_adapt_the_account_for_a_lesser_intellect_while_the_recipient_gains_power_to_understand_it Agent Truth teacher pupil lesson turns strengthens adapts suited receives knows attention strength articulation adapted offered learn
  exact ⟨h,embodied _ (adapted _ articulation)⟩

/-- ST I. 111.1, ad 1 Augustine’s unwilling worshipper. -/
theorem being_brought_to_the_altar_without_consent_and_believing_what_one_hears_have_distinct_voluntary_conditions
    (Person : Type)
    (hearer : Person)
    (present presented willing believes : Person → Prop)
    (rite : present hearer ∧ presented hearer)
    (unwilling : ¬ willing hearer)
    (interior : ∀ p, believes p → willing p)
    : (present hearer ∧ presented hearer ∧ ¬ believes hearer) ∧ ¬ (∀ p, present p → presented p → believes p) := by
  have n := fun b => unwilling (interior _ b)
  exact ⟨⟨rite.1,rite.2,n⟩,fun f => n (f _ rite.1 rite.2)⟩

/-- ST I. 111.1, ad 1 The habit and the route of hearing. -/
theorem the_divine_source_of_the_believers_habit_is_compatible_with_an_angel_revealing_and_a_preacher_conveying_the_same_article
    (Agent Truth : Type)
    (god angel preacher hearer : Agent)
    (creed task : Truth)
    (infuses : Agent → Agent → Prop)
    (reveals preaches presents : Agent → Truth → Prop)
    (article : Truth → Prop)
    (habit : infuses god hearer)
    (unique : ∀ a p, infuses a p → a = god)
    (distinct : angel ≠ god ∧ preacher ≠ god)
    (witness : reveals angel creed ∧ preaches preacher creed)
    (teaching : ∀ a t, (reveals a t ∨ preaches a t) → presents a t)
    (practical : reveals angel task ∧ ¬ article task)
    : (presents angel creed ∧ presents preacher creed) ∧ (¬ infuses angel hearer ∧ ¬ infuses preacher hearer) ∧ (∃ t, presents angel t ∧ ¬ article t) ∧ infuses god hearer := by
  exact ⟨⟨teaching _ _ (Or.inl witness.1),teaching _ _ (Or.inr witness.2)⟩,⟨fun h => distinct.1 (unique _ _ h),fun h => distinct.2 (unique _ _ h)⟩,⟨task,teaching _ _ (Or.inl practical.1),practical.2⟩,habit⟩

/-- ST I. 111.1, ad 2 Holding the sensible evidence fixed. -/
theorem a_strengthened_intellect_can_find_a_further_truth_in_the_same_evidence_without_receiving_a_new_creature_as_its_object
    (Stage Evidence Truth : Type)
    (before after : Stage)
    (source : Stage → Evidence)
    (reaches : Stage → Truth → Prop)
    (higher : Truth)
    (sameEvidence : source before = source after)
    (gain : ¬ reaches before higher ∧ reaches after higher)
    : (source before = source after ∧ before ≠ after) ∧ ¬ (∀ a b, source a = source b → (∀ t, reaches a t ↔ reaches b t)) := by
  exact ⟨⟨sameEvidence,fun e => gain.1 (e ▸ gain.2)⟩,fun h => gain.1 ((h _ _ sameEvidence higher).2 gain.2)⟩

/-- ST I. 111.1, ad 3 The object recognized and the principle investigated. -/
theorem recognizing_ones_present_act_of_thought_does_not_by_itself_identify_the_created_helper_or_define_intellect
    (Subject Act : Type)
    (pupil : Subject)
    (thought : Act)
    (performs aware : Subject → Act → Prop)
    (recognizes definesNature knowsHelper : Subject → Prop)
    (thinking : performs pupil thought)
    (reflexive : ∀ x t, performs x t → aware x t)
    (recognition : ∀ x t, performs x t → aware x t → recognizes x)
    (unresolved : ¬ definesNature pupil)
    (hidden : ¬ knowsHelper pupil)
    : (recognizes pupil ∧ ¬ definesNature pupil ∧ ¬ knowsHelper pupil) ∧ ¬ (∀ x, recognizes x → knowsHelper x) := by
  have h := socrates_can_recognize_that_he_thinks_while_still_having_to_inquire_into_the_nature_of_thought Subject Act pupil thought performs aware recognizes definesNature thinking reflexive recognition unresolved
  exact ⟨⟨h.1.1,h.1.2,hidden⟩,fun f => hidden (f _ h.1.1)⟩

end Aquinas.Prima
