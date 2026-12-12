import Scholasticism.Lombard.FaithAssentAndUnderstandingArguments
import Scholasticism.Aquinas.SocratesKnowingThatHeThinksAndTheInquiryIntoWhatAMindIs

namespace Aquinas.Prima

/-- ST I. 87.2, arg. 1 The believer’s assurance. -/
theorem the_faith_the_believer_now_sees_in_himself_can_be_directed_to_an_object_that_he_does_not_see
    (Item : Type)
    (faith article : Item)
    (seen believed : Item → Prop)
    (awareness : seen faith)
    (assent : believed article)
    (unseen : ∀ x, believed x → ¬ seen x)
    : (seen faith ∧ ¬ seen article) ∧ faith ≠ article ∧ (∃ x, believed x ∧ ¬ seen x) := by
  have h := Lombard.awareness_of_ones_own_faith_does_not_make_its_object_visible faith article seen believed awareness assent unseen
  exact ⟨⟨awareness,unseen _ assent⟩,h⟩

/-- ST I. 87.2, arg. 2 What resides in the intellect. -/
theorem both_a_habit_and_a_sensible_likeness_can_be_present_to_the_knower_without_both_being_its_present_object
    (Item : Type)
    (habit species : Item)
    (interior attended operative : Item → Prop)
    (habitCase : interior habit ∧ operative habit ∧ ¬ attended habit)
    (speciesCase : interior species)
    : (interior species ∧ interior habit ∧ operative habit) ∧ ¬ (∀ x, interior x → attended x) := by
  exact ⟨⟨speciesCase,habitCase.1,habitCase.2.1⟩,fun all => habitCase.2.2 (all _ habitCase.1)⟩

/-- ST I. 87.2, arg. 3 The explanatory role of a habit. -/
theorem a_disposition_enabling_an_act_of_knowledge_need_not_be_the_better_known_object_of_that_act
    (Item : Type)
    (habit conclusion : Item)
    (enables : Item → Item → Prop)
    (attended : Item → Prop)
    (reason : enables habit conclusion)
    (exercise : attended conclusion ∧ ¬ attended habit)
    : habit ≠ conclusion ∧ ¬ (∀ x y, enables x y → attended y → attended x) := by
  exact ⟨fun e => exercise.2 (e.symm ▸ exercise.1),fun all => exercise.2 (all _ _ reason exercise.1)⟩

/-- ST I. 87.2, s. c. Acts before powers in the order of account. -/
theorem the_activity_considered_in_defining_a_power_also_supplies_the_explanatory_route_to_a_disposition_for_that_activity
    (Item : Type)
    (object act power habit : Item)
    (prior : Item → Item → Prop)
    (activity : prior object act)
    (faculty : prior act power)
    (disposition : prior act habit)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    : (prior object power ∧ prior object habit) ∧ prior act habit := by
  exact ⟨⟨transitive _ _ _ activity faculty,transitive _ _ _ activity disposition⟩,disposition⟩

/-- ST I. 87.2, co. Presence, exercise and inquiry. -/
theorem perceiving_an_act_characteristic_of_a_habit_can_reveal_its_possession_before_a_complete_definition_is_available
    (Habit Act : Type)
    (habit : Habit)
    (deed : Act)
    (produces : Habit → Act → Prop)
    (noticed : Act → Prop)
    (characteristic : Act → Habit → Prop)
    (recognized defined : Habit → Prop)
    (cause : produces habit deed)
    (perception : noticed deed)
    (identifying : characteristic deed habit)
    (evidence : ∀ h d, produces h d → noticed d → characteristic d h → recognized h)
    (inquiry : ¬ defined habit)
    : (recognized habit ∧ ¬ defined habit) ∧ ¬ (∀ h, recognized h → defined h) := by
  have h := a_habit_is_detected_through_its_characteristic_act Habit Act habit deed produces noticed characteristic recognized cause perception identifying evidence
  exact ⟨⟨h,inquiry⟩,fun all => inquiry (all _ h)⟩

/-- ST I. 87.2, ad 1 The interior act of the heart. -/
theorem a_believers_inward_awareness_of_assent_can_disclose_faith_without_a_visible_bodily_sign
    (Occasion : Type)
    (silent : Occasion)
    (perceivesBelieving knowsFaith outward : Occasion → Prop)
    (interior : perceivesBelieving silent)
    (silence : ¬ outward silent)
    (route : ∀ s, perceivesBelieving s → knowsFaith s)
    : (knowsFaith silent ∧ ¬ outward silent) ∧ ¬ (∀ s, knowsFaith s → outward s) := by
  have h := route _ interior
  exact ⟨⟨h,silence⟩,fun all => silence (all _ h)⟩

/-- ST I. 87.2, ad 2 The habit in use. -/
theorem the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act
    (Item : Type)
    (habit triangle : Item)
    (used attended : Item → Prop)
    (disposition : used habit ∧ ¬ attended habit)
    (objectCase : attended triangle)
    : habit ≠ triangle ∧ (∃ x, used x ∧ ¬ attended x) ∧ ¬ (∀ x, used x → attended x) := by
  exact ⟨fun e => disposition.2 (e.symm ▸ objectCase),⟨habit,disposition⟩,fun all => disposition.2 (all _ disposition.1)⟩

/-- ST I. 87.2, ad 3 Health, life and medicine. -/
theorem health_sought_for_life_and_health_produced_by_medicine_reverse_the_rank_of_the_other_term_in_desire
    (Good : Type)
    (life health medicine : Good)
    (desired : Good → Nat)
    (forEnd producedBy : Good → Good → Prop)
    (endCase : forEnd health life)
    (meansCase : producedBy health medicine)
    (ordering : ∀ x y, forEnd x y → desired x < desired y)
    (comparison : desired medicine < desired health)
    : (desired medicine < desired health ∧ desired health < desired life) ∧ ¬ (∀ x y, producedBy x y → desired x < desired y) := by
  exact ⟨⟨comparison,ordering _ _ endCase⟩,fun all => by have contrast := all _ _ meansCase; omega⟩

end Aquinas.Prima
