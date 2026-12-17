import Scholasticism.Aquinas.SecondaryAgents

namespace Aquinas.Prima

/-- ST I.84 prologue. Why appetite is deferred. -/
theorem theological_relevance_and_allocation_to_the_first_part_are_distinct_for_acts_of_appetite
    (Kind : Type)
    (understanding appetite : Kind)
    (relevant moral here secondPart : Kind → Prop)
    (objects : relevant understanding ∧ relevant appetite)
    (ethics : moral appetite)
    (allocation : ∀ x, moral x → secondPart x)
    (division : ∀ x, secondPart x → ¬ here x)
    (current : here understanding)
    : (relevant appetite ∧ secondPart appetite ∧ ¬ here appetite) ∧ ¬ (∀ x, relevant x → here x) ∧ understanding ≠ appetite := by
  have deferred := allocation _ ethics
  have absent := division _ deferred
  exact ⟨⟨objects.2,deferred,absent⟩,fun all => absent (all _ objects.2),fun e => absent (e ▸ current)⟩

/-- ST I.84 prologue. Dependence across the division. -/
theorem an_organ_can_be_a_prerequisite_of_an_intellectual_act_even_when_its_proper_operation_is_outside_the_direct_inquiry
    (Person Kind : Type)
    (learner : Person)
    (nature : Kind)
    (understands considers turns : Person → Kind → Prop)
    (direct prerequisite : Kind → Prop)
    (intellect sense : Kind)
    (thinking : understands learner nature)
    (embodied : ∀ x f, understands x f → considers x f)
    (access : ∀ x f, considers x f → turns x f)
    (depends : turns learner nature → prerequisite sense)
    (subject : direct intellect ∧ ¬ direct sense)
    : (turns learner nature ∧ prerequisite sense) ∧ ¬ (∀ t, prerequisite t → direct t) := by
  have image := embodied_understanding_requires_a_return_to_phantasms Person Kind learner nature understands considers turns thinking embodied access
  have need := depends image
  exact ⟨⟨image,need⟩,fun all => subject.2 (all _ need)⟩

/-- ST I.93 prologue. An image as the term of production. -/
theorem being_made_to_the_image_of_god_can_supply_an_end_of_production_without_equality_with_the_exemplar
    (Kind : Type)
    (human god : Kind)
    (resembles derived image perfect equal : Kind → Kind → Prop)
    (reachesEnd : Kind → Prop)
    (likeness : resembles human god)
    (origin : derived human god)
    (meaning : ∀ x y, resembles x y → derived x y → image x y)
    (standard : ∀ x y, perfect x y → equal x y)
    (disparity : ¬ equal human god)
    (endRule : ∀ x, image x god → reachesEnd x)
    : (reachesEnd human ∧ image human god ∧ ¬ perfect human god) ∧ ¬ (∀ x, reachesEnd x → perfect x god) := by
  have h := derivative_likeness_can_be_an_imperfect_image Kind human god resembles derived image perfect equal likeness origin meaning standard disparity
  have endAt := endRule _ h.1
  exact ⟨⟨endAt,h⟩,fun all => h.2 (all _ endAt)⟩

/-- ST I.105 prologue. Two questions about the cause of change. -/
theorem one_effect_of_governance_can_be_the_work_of_a_created_agent_and_of_the_one_that_sustains_its_power
    (Person Kind : Type)
    (god agent : Person)
    (effect : Kind)
    (acts : Person → Kind → Prop)
    (sustains : Person → Person → Prop)
    (actsThrough : Person → Person → Kind → Prop)
    (secondary : acts agent effect)
    (support : sustains god agent)
    (concurrence : ∀ x y e, sustains x y → acts y e → actsThrough x y e)
    : (acts agent effect ∧ actsThrough god agent effect) ∧ ¬ (∀ e, acts agent e → ¬ actsThrough god agent e) := by
  have h := operative_secondary_causality_depends_on_a_sustained_power Person Kind god agent effect acts sustains actsThrough secondary support concurrence
  exact ⟨h,fun rule => rule _ h.1 h.2⟩

/-- ST I.106 prologue. The source of a creature’s activity. -/
theorem the_spiritual_and_bodily_constitution_of_a_human_agent_requires_a_third_case_beside_the_two_pure_ones
    (Kind : Type)
    (angel body human : Kind)
    (spiritual corporeal : Kind → Prop)
    (angelic : spiritual angel ∧ ¬ corporeal angel)
    (bodily : corporeal body ∧ ¬ spiritual body)
    (humanity : spiritual human ∧ corporeal human)
    : (human ≠ angel ∧ human ≠ body) ∧ ¬ (∀ x, (spiritual x ∧ ¬ corporeal x) ∨ (corporeal x ∧ ¬ spiritual x)) := by
  refine ⟨⟨fun e => angelic.2 (e ▸ humanity.2),fun e => bodily.2 (e ▸ humanity.1)⟩,?_⟩
  intro all
  rcases all human with h | h
  · exact h.2 humanity.2
  · exact h.2 humanity.1

/-- ST I.108 prologue. The earlier result about illumination. -/
theorem the_established_direction_of_illumination_distinguishes_an_ordered_pair_of_angels_and_excludes_mutual_illumination_in_that_respect
    (Kind : Type)
    (higher lower : Kind)
    (superior illuminates : Kind → Kind → Prop)
    (light : illuminates higher lower)
    (ranks : ∀ x y, illuminates x y → superior x y)
    (strict : ∀ x y, superior x y → ¬ superior y x)
    : (superior higher lower ∧ ¬ illuminates lower higher) ∧ higher ≠ lower := by
  have rank := ranks _ _ light
  have absent := angelic_illumination_obeys_the_order_of_intellectual_rank Kind higher lower superior illuminates rank strict ranks
  exact ⟨⟨rank,absent⟩,fun e => by subst higher; exact absent light⟩

/-- ST I.117 prologue. Teaching as an action of a composite agent. -/
theorem a_human_agents_teaching_can_depend_on_the_pupils_own_inference_without_making_the_teacher_the_subject_of_that_act
    (Person Kind : Type)
    (pupil teacher : Person)
    (premise conclusion : Kind)
    (knows : Person → Kind → Prop)
    (shows canInfer : Person → Kind → Kind → Prop)
    (prior : knows pupil premise)
    (exposition : shows teacher premise conclusion)
    (instruction : ∀ p q, shows teacher p q → canInfer pupil p q)
    (inference : ∀ x p q, knows x p → canInfer x p q → knows x q)
    (different : pupil ≠ teacher)
    : (shows teacher premise conclusion ∧ knows pupil conclusion) ∧ (∃ x y, x ≠ y ∧ shows y premise conclusion ∧ knows x conclusion) := by
  have h := a_teacher_can_supply_the_order_by_which_a_learner_demonstrates Person Kind pupil teacher premise conclusion knows shows canInfer prior exposition instruction inference
  exact ⟨⟨exposition,h⟩,pupil,teacher,different,exposition,h⟩

/-- ST I.119 prologue. The distinction presupposed by a question about nutrition. -/
theorem the_generative_principle_assumed_in_the_question_need_not_be_a_determinate_member_of_the_parent
    (Kind : Type)
    (material member : Kind)
    (nutritive determinate potential generative : Kind → Prop)
    (food : nutritive material)
    (whole : potential material)
    (form : ∀ x, potential x → ¬ determinate x)
    (seed : ∀ x, nutritive x → potential x → generative x)
    (existingMember : determinate member)
    : (generative material ∧ ¬ determinate material) ∧ material ≠ member := by
  have h := the_generative_material_is_potential_to_the_whole_in_aquinas_account Kind material nutritive determinate potential generative food whole form seed
  exact ⟨h,fun e => h.2 (e.symm ▸ existingMember)⟩

end Aquinas.Prima
