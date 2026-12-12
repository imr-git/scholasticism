import Scholasticism.Aquinas.TheRangeOfProvidenceAndTheEffectsOfSecondaryCauses

namespace Aquinas.Prima

/-- ST I. 117.1, arg. 1 Jerome on the title Rabbi. -/
theorem the_reservation_of_divine_honor_to_one_teacher_does_not_exclude_a_human_teacher_in_a_ministerial_role
    (Agent : Type)
    (master guide : Agent)
    (principal minister divineHonor : Agent → Prop)
    (one : principal master)
    (role : minister guide ∧ ¬ principal guide)
    (reservation : ∀ x, divineHonor x → principal x)
    : (principal master ∧ minister guide ∧ ¬ divineHonor guide) ∧ ¬ (∀ x, minister x → divineHonor x) := by
  have n : ¬ divineHonor guide := fun h => role.2 (reservation _ h)
  exact ⟨⟨one,role.1,n⟩,fun all => n (all _ role.1)⟩

/-- ST I. 117.1, arg. 2 A habit and an active physical quality. -/
theorem teaching_that_guides_a_pupils_act_can_produce_learning_without_communicating_a_quality_in_the_manner_of_heat
    (Work : Type)
    (teaching : Work)
    (guides produces imprints : Work → Prop)
    (lesson : guides teaching)
    (assistance : ∀ x, guides x → produces x)
    (mode : ¬ imprints teaching)
    : (produces teaching ∧ ¬ imprints teaching) ∧ ¬ (∀ x, produces x → imprints x) := by
  have h := assistance _ lesson
  exact ⟨⟨h,mode⟩,fun all => mode (all _ h)⟩

/-- ST I. 117.1, arg. 3 The conditions of knowing and the giver of those conditions. -/
theorem the_teacher_can_assist_the_use_of_an_intellectual_light_and_a_representation_without_being_the_source_of_both
    (Agent : Type)
    (pupil teacher : Agent)
    (possessesLight forms directs givesLight : Agent → Prop)
    (learner : possessesLight pupil ∧ forms pupil)
    (lesson : directs teacher ∧ ¬ givesLight teacher)
    : (possessesLight pupil ∧ forms pupil ∧ directs teacher) ∧ ¬ (∀ x, directs x → givesLight x) := by
  exact ⟨⟨learner.1,learner.2,lesson.1⟩,fun all => lesson.2 (all _ lesson.1)⟩

/-- ST I. 117.1, arg. 4 The Latin hearer and the Greek words. -/
theorem uninterpreted_words_and_understood_examples_have_different_conditions_for_informing_a_learner
    (Sign : Type)
    (greek exampleSign : Sign)
    (understood indicatesNew : Sign → Prop)
    (unknown : ¬ understood greek)
    (exampleCase : understood exampleSign ∧ indicatesNew exampleSign)
    : (greek ≠ exampleSign ∧ (∃ s, understood s ∧ indicatesNew s)) ∧ ¬ (∀ s, understood s → ¬ indicatesNew s) := by
  exact ⟨⟨fun eq => unknown (eq ▸ exampleCase.1),⟨exampleSign,exampleCase⟩⟩,fun all => all _ exampleCase.1 exampleCase.2⟩

/-- ST I. 117.1, s. c. The apostle’s office. -/
theorem pauls_commission_as_teacher_of_the_nations_provides_a_human_witness_against_the_absolute_exclusion_of_teaching
    (Agent : Type)
    (paul : Agent)
    (human appointed teacher : Agent → Prop)
    (person : human paul)
    (commission : appointed paul)
    (office : ∀ x, appointed x → teacher x)
    : (∃ x, human x ∧ teacher x) ∧ ¬ (∀ x, human x → ¬ teacher x) := by
  have h := office _ commission
  exact ⟨⟨paul,person,h⟩,fun all => all _ person h⟩

/-- ST I. 117.1, co. Averroes and the common object. -/
theorem agreement_about_one_known_truth_can_survive_the_failure_of_the_hypothesis_of_one_numerically_identical_habit_of_science
    (Agent Habit Fact : Type)
    (teacher pupil : Agent)
    (science mind : Agent → Habit)
    (objectKnown : Agent → Fact)
    (physical : Prop)
    (same : objectKnown teacher = objectKnown pupil)
    (persons : mind teacher ≠ mind pupil)
    (noPhysical : ¬ physical)
    (subject : ∀ x y, science x = science y → mind x = mind y)
    : objectKnown teacher = objectKnown pupil ∧ ¬ (physical ∨ science teacher = science pupil) := by
  exact ⟨same,fun choices => persons (treating_instruction_as_transfer_of_one_numerically_identical_science_would_require_a_shared_subject Agent Habit teacher pupil science mind physical noPhysical choices subject).2⟩

/-- ST I. 117.1, co. What the recollection account would require. -/
theorem a_correct_answer_after_questioning_and_the_ability_to_learn_it_need_not_be_an_initial_science_recovered_from_memory
    (Stage : Type)
    (first corrected : Stage)
    (correct settled able : Stage → Prop)
    (initial : ¬ correct first)
    (later : correct corrected ∧ ¬ settled corrected)
    (knowledge : ∀ s, settled s → correct s)
    (capacity : able first)
    : (able first ∧ ¬ settled first ∧ correct corrected) ∧ ¬ (∀ s, correct s → settled s) := by
  have h := a_true_response_after_questioning_neither_entails_prior_knowledge_nor_settles_platos_account_of_true_opinion Stage first corrected correct settled initial later knowledge
  exact ⟨⟨capacity,h.1⟩,h.2.2⟩

/-- ST I. 117.1, co. Three kinds of productive assistance. -/
theorem the_physicians_help_and_the_teachers_demonstration_presuppose_an_active_principle_in_the_recipient_where_building_a_house_does_not
    (Effect : Type)
    (house health learning : Effect)
    (internal external : Effect → Prop)
    (artifact : external house ∧ ¬ internal house)
    (medicine : external health ∧ internal health)
    (lesson : external learning ∧ internal learning)
    : (house ≠ health ∧ house ≠ learning) ∧ (∃ e, external e ∧ internal e) ∧ ¬ (∀ e, external e → ¬ internal e) := by
  exact ⟨⟨fun eq => artifact.2 (eq ▸ medicine.2),fun eq => artifact.2 (eq ▸ lesson.2)⟩,⟨learning,lesson⟩,fun all => all _ medicine.1 medicine.2⟩

/-- ST I. 117.1, co. The two services of a teacher. -/
theorem supplying_a_known_premise_and_the_order_of_demonstration_can_yield_a_new_conclusion_by_the_pupils_own_inference
    (Agent Claim : Type)
    (pupil teacher : Agent)
    (premise conclusion : Claim)
    (before after : Agent → Claim → Prop)
    (presents canInfer : Agent → Claim → Claim → Prop)
    (prior : before pupil premise)
    (retains : ∀ x p, before x p → after x p)
    (ignorant : ¬ before pupil conclusion)
    (instruction : presents teacher premise conclusion)
    (bridge : ∀ p q, presents teacher p q → canInfer pupil p q)
    (inference : ∀ x p q, after x p → canInfer x p q → after x q)
    : (¬ before pupil conclusion ∧ after pupil conclusion) ∧ premise ≠ conclusion := by
  have h := a_teacher_can_supply_the_order_by_which_a_learner_demonstrates Agent Claim pupil teacher premise conclusion after presents canInfer (retains _ _ prior) instruction bridge inference
  exact ⟨⟨ignorant,h⟩,fun eq => ignorant (eq ▸ prior)⟩

/-- ST I. 117.1, ad 1 The Psalms on teaching and healing. -/
theorem the_divine_source_of_the_intellectual_light_and_the_outward_ministry_of_the_teacher_are_compatible_in_one_lesson
    (Power Agent : Type)
    (nature light : Power)
    (physician teacher god : Agent)
    (source helps : Agent → Power → Prop)
    (gifts : source god nature ∧ source god light)
    (works : helps physician nature ∧ helps teacher light)
    (distinction : ¬ source teacher light)
    : (source god nature ∧ helps physician nature) ∧ (source god light ∧ helps teacher light) ∧ ¬ (∀ a p, helps a p → source a p) := by
  exact ⟨⟨gifts.1,works.1⟩,⟨gifts.2,works.2⟩,fun all => distinction (all _ _ works.2)⟩

/-- ST I. 117.1, ad 2 Knowledge as a directive habit. -/
theorem a_teachers_knowledge_can_direct_the_delivery_of_an_explanation_without_acting_as_an_impressed_quality
    (Item : Type)
    (habit exposition verdict : Item)
    (guides helps : Item → Item → Prop)
    (craft : guides habit exposition)
    (use : helps exposition verdict)
    (distinct : habit ≠ verdict)
    : (∃ x, guides habit x ∧ helps x verdict) ∧ habit ≠ verdict := by
  exact ⟨⟨exposition,craft,use⟩,distinct⟩

/-- ST I. 117.1, ad 3 Who forms the intelligible conception?. -/
theorem the_external_sign_can_prompt_the_pupil_to_form_a_conception_that_the_teacher_does_not_directly_produce
    (Agent Thought : Type)
    (teacher pupil : Agent)
    (thought : Thought)
    (prompts : Agent → Agent → Thought → Prop)
    (forms : Agent → Thought → Prop)
    (sign : prompts teacher pupil thought)
    (action : ∀ x y t, prompts x y t → forms y t)
    (direct : ¬ forms teacher thought)
    : (prompts teacher pupil thought ∧ forms pupil thought ∧ pupil ≠ teacher) ∧ ¬ (∀ x y t, prompts x y t → forms x t) := by
  have h := action _ _ _ sign
  exact ⟨⟨sign,h,fun eq => direct (eq ▸ h)⟩,fun all => direct (all _ _ _ sign)⟩

/-- ST I. 117.1, ad 4 The learner’s two degrees of knowledge. -/
theorem a_general_prior_grasp_can_ground_new_determinate_knowledge_without_making_the_discoverer_their_own_teacher
    (Agent Claim : Type)
    (pupil : Agent)
    (target : Claim)
    (general exactBefore exactAfter : Agent → Claim → Prop)
    (teaches : Agent → Agent → Claim → Prop)
    (start : general pupil target ∧ ¬ exactBefore pupil target)
    (discovery : exactAfter pupil target)
    (prior : ∀ x y c, teaches x y c → exactBefore x c)
    : (general pupil target ∧ exactAfter pupil target ∧ ¬ teaches pupil pupil target) ∧ ¬ (∀ x c, exactAfter x c → teaches x x c) := by
  have n : ¬ teaches pupil pupil target := fun h => start.2 (prior _ _ _ h)
  exact ⟨⟨start.1,discovery,n⟩,fun all => n (all _ _ discovery)⟩

end Aquinas.Prima
