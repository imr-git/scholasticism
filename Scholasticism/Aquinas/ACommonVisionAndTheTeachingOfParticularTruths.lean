import Scholasticism.Aquinas.ThreeGradesOfMiracleAndTheMeasureOfCreatedPower

namespace Aquinas.Prima

/-- ST I. 106.1, arg. 1 What will everyone know?. -/
theorem jeremiahs_promise_of_universal_knowledge_does_not_exclude_one_blessed_person_teaching_another_about_a_different_object
    (Person Object : Type)
    (master pupil : Person)
    (lord work : Object)
    (knows : Person → Object → Prop)
    (common : ∀ p, knows p lord)
    (difference : knows master work ∧ ¬ knows pupil work)
    : work ≠ lord ∧ (∃ t, knows master t ∧ ¬ knows pupil t) ∧ ¬ (∀ t, knows master t → knows pupil t) := by
  exact ⟨fun eq => difference.2 (eq ▸ common _),⟨work,difference⟩,fun all => difference.2 (all _ difference.1)⟩

/-- ST I. 106.1, arg. 2 Which light must the teacher give?. -/
theorem reserving_the_three_gifts_of_light_to_god_only_excludes_angelic_teaching_if_teaching_must_bestow_one_of_the_gifts
    (Agent Gift : Type)
    (god angel : Agent)
    (gives : Agent → Gift → Prop)
    (teaches : Agent → Prop)
    (gifts : ∀ a g, gives a g → a = god)
    (transfer : ∀ a, teaches a → (∃ g, gives a g))
    (distinct : angel ≠ god)
    : ¬ teaches angel ∧ (∀ a, teaches a → a = god) := by
  have rule : ∀ a, teaches a → a = god := fun a h => (transfer _ h).elim (fun g w => gifts _ g w)
  exact ⟨fun h => distinct (rule _ h),rule⟩

/-- ST I. 106.1, arg. 3 Augustine on formation without an intervening creature. -/
theorem the_immediate_formation_of_the_mind_as_an_image_does_not_exclude_a_teacher_presenting_a_truth_to_that_mind
    (Being : Type)
    (god mind teacher : Being)
    (forms instructs : Being → Being → Prop)
    (image : forms god mind)
    (exclusive : ∀ x, forms x mind → x = god)
    (lesson : instructs teacher mind)
    (creature : teacher ≠ god)
    : (forms god mind ∧ instructs teacher mind ∧ ¬ forms teacher mind) ∧ ¬ (∀ x p, instructs x p → forms x p) := by
  have n := fun f => creature (exclusive _ f)
  exact ⟨⟨image,lesson,n⟩,fun all => n (all _ _ lesson)⟩

/-- ST I. 106.1, s. c. The two hierarchies in Dionysius. -/
theorem the_second_hierarchys_purification_illumination_and_perfection_by_the_first_provide_another_instructed_angel
    (Angel : Type)
    (higher lower : Angel)
    (first middle : Angel → Prop)
    (purifies enlightens perfects : Angel → Angel → Prop)
    (ranks : first higher ∧ middle lower)
    (disjoint : ∀ a, first a → ¬ middle a)
    (triad : purifies higher lower ∧ enlightens higher lower ∧ perfects higher lower)
    : higher ≠ lower ∧ (∃ a b, a ≠ b ∧ enlightens a b) ∧ (purifies higher lower ∧ perfects higher lower) := by
  have d : higher ≠ lower := fun e => disjoint _ ranks.1 (e ▸ ranks.2)
  exact ⟨d,⟨higher,lower,d,triad.2.1⟩,triad.1,triad.2.2⟩

/-- ST I. 106.1, co. To make known what was hidden. -/
theorem a_minister_who_reveals_a_formerly_hidden_dispensation_need_not_be_the_origin_of_the_mystery_revealed
    (Being Truth : Type)
    (god minister learner : Being)
    (mystery : Truth)
    (originates knows : Being → Truth → Prop)
    (discloses : Being → Being → Truth → Prop)
    (source : originates god mystery)
    (unique : ∀ a, originates a mystery → a = god)
    (commissioned : knows minister mystery ∧ discloses minister learner mystery)
    (receives : ∀ a b t, knows a t → discloses a b t → knows b t)
    (separate : minister ≠ god)
    : (knows learner mystery ∧ ¬ originates minister mystery) ∧ originates god mystery := by
  exact ⟨⟨receives _ _ _ commissioned.1 commissioned.2,fun h => separate (unique _ h)⟩,source⟩

/-- ST I. 106.1, co. Strengthening and dividing what is taught. -/
theorem a_higher_teacher_can_adapt_the_account_for_a_lesser_intellect_while_the_recipient_gains_power_to_understand_it
    (Angel Truth : Type)
    (teacher pupil : Angel)
    (lesson : Truth)
    (turns strengthens : Angel → Angel → Prop)
    (divides : Angel → Truth → Prop)
    (suited receives : Truth → Angel → Prop)
    (understands : Angel → Truth → Prop)
    (attention : turns teacher pupil)
    (strength : ∀ a b, turns a b → strengthens a b)
    (articulation : divides teacher lesson)
    (adapted : ∀ t, divides teacher t → suited t pupil)
    (offered : receives lesson pupil)
    (learn : ∀ t p, suited t p → receives t p → understands p t)
    : strengthens teacher pupil ∧ understands pupil lesson := by
  have h := illumination_adapts_a_universal_truth_to_a_lesser_recipient Angel Truth teacher pupil lesson divides suited receives understands articulation adapted offered learn
  exact ⟨strength _ _ attention,h⟩

/-- ST I. 106.1, co. Why both intellects act in teaching. -/
theorem cajetans_teacher_and_learner_form_corresponding_concepts_of_one_thing_while_only_the_learners_concept_is_new_to_the_learner
    (Agent Concept Object : Type)
    (teacher learner : Agent)
    (taught learned : Concept)
    (bearer : Concept → Agent)
    (about : Concept → Object)
    (owners : bearer taught = teacher ∧ bearer learned = learner)
    (subjects : teacher ≠ learner)
    (same : about taught = about learned)
    : taught ≠ learned ∧ about taught = about learned ∧ ¬ (∀ p q, about p = about q → p = q) := by
  have unequal : taught ≠ learned := fun eq => subjects (owners.1.symm.trans ((congrArg bearer eq).trans owners.2))
  exact ⟨unequal,same,fun all => unequal (all _ _ same)⟩

/-- ST I. 106.1, ad 1 Vision of the essence and knowledge of the works. -/
theorem immediate_vision_of_the_same_divine_essence_does_not_give_created_knowers_an_exhaustive_knowledge_of_every_possible_effect
    (Angel Effect : Type)
    (higher lower : Angel)
    (created comprehends seesEssence : Angel → Prop)
    (possible : Effect → Prop)
    (known : Angel → Effect → Prop)
    (vision : seesEssence higher ∧ seesEssence lower)
    (derived : created lower)
    (exhaustive : ∀ a, (∀ e, possible e → known a e) → comprehends a)
    (finite : ∀ a, created a → ¬ comprehends a)
    : (seesEssence higher ∧ seesEssence lower) ∧ (∃ e, possible e ∧ ¬ known lower e) := by
  have h := all_possible_effects_would_comprehend_power Angel Effect created comprehends possible known exhaustive finite
  exact ⟨vision,h _ derived⟩

/-- ST I. 106.1, ad 2 Illumination within the three domains. -/
theorem strengthening_a_received_light_and_showing_a_truth_that_concerns_grace_do_not_confer_grace_on_the_learner
    (Agent Truth : Type)
    (god teacher pupil : Agent)
    (aboutGrace : Truth)
    (teaches : Agent → Agent → Truth → Prop)
    (grantsLight : Agent → Agent → Prop)
    (knows : Agent → Truth → Prop)
    (work : teaches teacher pupil aboutGrace)
    (learning : ∀ a b t, teaches a b t → knows b t)
    (gift : ∀ a p, grantsLight a p → a = god)
    (creature : teacher ≠ god)
    : (knows pupil aboutGrace ∧ ¬ grantsLight teacher pupil) ∧ ¬ (∀ a b t, teaches a b t → grantsLight a b) := by
  have n : ¬ grantsLight teacher pupil := fun h => creature (gift _ _ h)
  exact ⟨⟨learning _ _ _ work,n⟩,fun all => n (all _ _ _ work)⟩

/-- ST I. 106.1, ad 3 Exemplar, completion and preparation. -/
theorem a_disposition_for_adhering_to_truth_can_come_through_a_created_teacher_while_the_exemplar_and_ultimate_end_remain_divine
    (Being : Type)
    (god teacher mind : Being)
    (prepares exemplar completes : Being → Being → Prop)
    (teaching : prepares teacher mind)
    (image : ∀ a, exemplar a mind → a = god)
    (endRule : ∀ a, completes a mind → a = god)
    (distinct : teacher ≠ god)
    : (prepares teacher mind ∧ ¬ exemplar teacher mind ∧ ¬ completes teacher mind) ∧ ¬ (∀ a, prepares a mind → completes a mind) := by
  have n := fun h => distinct (endRule _ h)
  exact ⟨⟨teaching,fun h => distinct (image _ h),n⟩,fun all => n (all _ teaching)⟩

end Aquinas.Prima
