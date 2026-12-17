import Scholasticism.Aquinas.TheCoinTheFootprintAndTheTwoTriadsOfVision

namespace Aquinas.Prima

/-- ST I. 93.7, arg. 1 Being, knowing and loving. -/
theorem the_certainty_of_being_can_be_presupposed_by_knowing_and_loving_it_without_being_the_present_act_of_either
    (Person : Type)
    (self : Person)
    (deceived existsNow knowsBeing lovesBeing : Person → Prop)
    (deception : ∀ x, deceived x → existsNow x)
    (certainty : knowsBeing self)
    (truthRule : ∀ x, knowsBeing x → existsNow x)
    (affection : lovesBeing self)
    : (existsNow self ∧ knowsBeing self ∧ lovesBeing self) ∧ ¬ (∃ x, deceived x ∧ ¬ existsNow x) := by
  exact ⟨⟨truthRule _ certainty,certainty,affection⟩,fun ⟨x,d,n⟩ => n (deception _ d)⟩

/-- ST I. 93.7, arg. 2 Mind, knowledge and love. -/
theorem the_presence_of_a_mind_as_the_bearer_of_knowledge_and_love_does_not_turn_the_bearer_into_an_act
    (Thing : Type)
    (mind knowledge love : Thing)
    (act : Thing → Prop)
    (ofSubject : Thing → Thing → Prop)
    (owner : ¬ act mind)
    (operations : act knowledge ∧ act love)
    (bearing : ofSubject knowledge mind ∧ ofSubject love mind)
    : (knowledge ≠ mind ∧ love ≠ mind) ∧ ¬ (∀ x y, act x → ofSubject x y → act y) := by
  exact ⟨⟨fun e => owner (e ▸ operations.1),fun e => owner (e ▸ operations.2)⟩,fun all => owner (all _ _ operations.1 bearing.1)⟩

/-- ST I. 93.7, arg. 3 Peter Lombard’s reading. -/
theorem the_masters_three_natural_powers_of_one_soul_provide_a_reading_of_the_names_distinct_from_three_actual_operations
    (Faculty Mind : Type)
    (memory intellect will : Faculty)
    (mind : Mind)
    (bearer role : Faculty → Mind)
    (active : Faculty → Prop)
    (one : bearer memory = mind)
    (two : bearer intellect = mind)
    (three : bearer will = mind)
    (mi : role memory ≠ role intellect)
    (mw : role memory ≠ role will)
    (iw : role intellect ≠ role will)
    (idle : ¬ active intellect)
    : (bearer memory = bearer intellect ∧ bearer intellect = bearer will) ∧ (memory ≠ intellect ∧ memory ≠ will ∧ intellect ≠ will) ∧ ¬ (∀ f, bearer f = mind → active f) := by
  have h := the_masters_three_relative_powers_can_share_one_mind_while_remaining_distinct_in_the_respects_he_names Faculty Mind memory intellect will mind bearer role one two three mi mw iw
  exact ⟨h.1,h.2,fun each => idle (each _ two)⟩

/-- ST I. 93.7, arg. 4 The enduring image. -/
theorem an_abiding_image_cannot_be_identical_without_qualification_to_a_particular_act_intermitted_during_sleep
    (Time : Type)
    (sleep : Time)
    (image act : Time → Prop)
    (endures : ∀ t, image t)
    (rests : ¬ act sleep)
    : (image sleep ∧ ¬ act sleep) ∧ ¬ (∀ t, image t ↔ act t) := by
  exact ⟨⟨endures _,rests⟩,fun every => rests ((every _).mp (endures _))⟩

/-- ST I. 93.7, s. c. Augustine’s actual vision. -/
theorem actual_vision_supplies_a_term_in_the_sensory_triad_that_is_absent_when_the_power_is_present_but_idle
    (Time : Type)
    (openEyes shut : Time)
    (power vision formedTriad : Time → Prop)
    (faculties : power openEyes ∧ power shut)
    (seeing : vision openEyes ∧ ¬ vision shut)
    (structureRule : ∀ t, formedTriad t ↔ power t ∧ vision t)
    : (formedTriad openEyes ∧ ¬ formedTriad shut) ∧ ¬ (∀ t, power t → formedTriad t) := by
  have no := fun h => seeing.2 ((structureRule _).mp h).2
  exact ⟨⟨(structureRule _).mpr ⟨faculties.1,seeing.1⟩,no⟩,fun each => no (each _ faculties.2)⟩

/-- ST I. 93.7, co. The order in the acts. -/
theorem the_love_of_the_interior_word_depends_on_the_knowledge_from_which_the_word_is_formed_in_present_thought
    (Act : Type)
    (knowledge word love : Act)
    (fromAct depends : Act → Act → Prop)
    (wordFrom : fromAct word knowledge)
    (loveFrom : fromAct love word)
    (origin : ∀ x y, fromAct x y → depends x y)
    (transitive : ∀ x y z, depends x y → depends y z → depends x z)
    : (depends word knowledge ∧ depends love word) ∧ depends love knowledge := by
  have endStep := the_order_from_knowledge_to_word_and_love_is_manifest_in_act Act knowledge word love fromAct depends wordFrom loveFrom origin transitive
  exact ⟨⟨origin _ _ wordFrom,origin _ _ loveFrom⟩,endStep⟩

/-- ST I. 93.7, ad 1 Two presentations of the same triad. -/
theorem a_mind_as_the_ground_of_the_human_mode_of_being_can_support_the_same_knowledge_and_love_in_both_augustinian_lists
    (Being : Type)
    (person animal : Being)
    (living mental knows loves : Being → Prop)
    (rational : living person ∧ mental person)
    (acts : knows person ∧ loves person)
    (lower : living animal ∧ ¬ mental animal)
    : (∃ x, living x ∧ mental x ∧ knows x ∧ loves x) ∧ ¬ (∀ x, living x → mental x) := by
  exact ⟨⟨person,rational.1,rational.2,acts⟩,fun all => lower.2 (all _ lower.1)⟩

/-- ST I. 93.7, ad 2 Knowing oneself under a description. -/
theorem knowing_that_one_remembers_and_wills_is_compatible_with_still_seeking_to_distinguish_the_mind_from_every_thing_it_is_not
    (Description : Type)
    (acts essence : Description)
    (known sought : Description → Prop)
    (certainty : known acts)
    (inquiry : sought essence ∧ ¬ known essence)
    : (known acts ∧ sought essence ∧ acts ≠ essence) ∧ ¬ (∀ x, known acts → sought x → known x) := by
  exact ⟨⟨certainty,inquiry.1,fun e => inquiry.2 (e ▸ certainty)⟩,fun all => inquiry.2 (all _ certainty inquiry.1)⟩

/-- ST I. 93.7, ad 3 Retention, present thought and love. -/
theorem keeping_knowledge_without_forming_a_word_and_actually_loving_the_word_are_different_uses_of_the_three_names
    (State Content : Type)
    (resting considering : State)
    (subject : Content)
    (retained thinks word joins : State → Content → Prop)
    (habit : retained resting subject ∧ retained considering subject)
    (rests : ¬ thinks resting subject)
    (considers : thinks considering subject)
    (formation : ∀ p k, word p k ↔ retained p k ∧ thinks p k)
    (unites : ∀ p k, word p k → joins p k)
    : (retained resting subject ∧ ¬ word resting subject) ∧ (word considering subject ∧ joins considering subject) ∧ ¬ (∀ p, retained p subject → word p subject) := by
  have h := forming_the_current_mental_word_and_loving_it_require_more_than_the_habitual_availability_of_its_source State Content resting considering subject retained thinks word joins habit rests considers formation unites
  exact ⟨h.1,h.2,fun all => h.1.2 (all _ h.1.1)⟩

/-- ST I. 93.7, ad 4 The sleeper and the limit of an interpretation. -/
theorem self_awareness_whenever_one_is_thinking_does_not_imply_continual_actual_self_awareness_in_a_sleeping_subject
    (Time : Type)
    (sleep wake : Time)
    (thinks selfAware retained : Time → Prop)
    (capacity : ∀ t, retained t)
    (awakeCase : thinks wake)
    (reflects : ∀ t, thinks t → selfAware t)
    (sleepCase : ¬ thinks sleep)
    (occurrence : ∀ t, selfAware t → thinks t)
    : (selfAware wake ∧ retained sleep ∧ ¬ selfAware sleep) ∧ ¬ (∀ t, retained t → selfAware t) := by
  have no : ¬ selfAware sleep := fun h => sleepCase (occurrence _ h)
  exact ⟨⟨reflects _ awakeCase,capacity _,no⟩,fun all => no (all _ (capacity _))⟩

end Aquinas.Prima
