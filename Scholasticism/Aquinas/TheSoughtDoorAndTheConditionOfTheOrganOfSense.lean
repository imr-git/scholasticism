import Scholasticism.Aquinas.StoredImpressionsTheDreamerAndTheInterpreter

namespace Aquinas.Prima

/-- ST I. 111.4, arg. 1 The living principle of perception. -/
theorem a_sensory_act_can_require_an_internal_living_power_even_when_an_external_object_is_needed_to_elicit_its_exercise
    (Stage : Type)
    (early later : Stage)
    (hasFaculty objectPresent senses : Stage → Prop)
    (life : hasFaculty early ∧ hasFaculty later)
    (change : ¬ objectPresent early ∧ objectPresent later)
    (need : ∀ t, senses t → objectPresent t)
    (elicited : ∀ t, hasFaculty t → objectPresent t → senses t)
    : (hasFaculty early ∧ ¬ senses early) ∧ senses later ∧ ¬ (∀ t, hasFaculty t → senses t) := by
  have n := fun h => change.1 (need _ h)
  exact ⟨⟨life.1,n⟩,elicited _ life.2 change.2,fun h => n (h _ life.1)⟩

/-- ST I. 111.4, arg. 2 The scope of the ranking of faculties. -/
theorem a_change_in_nutritive_or_sensory_activity_does_not_entail_the_production_of_a_new_natural_power
    (Stage Faculty : Type)
    (early later : Stage)
    (bearer : Stage → Faculty)
    (activity : Stage → Nat)
    (same : bearer early = bearer later)
    (unequal : activity early < activity later)
    : early ≠ later ∧ ¬ (∀ t s, bearer t = bearer s → activity t = activity s) := by
  have n := Nat.ne_of_lt unequal
  exact ⟨fun e => n (congrArg activity e),fun h => n (h _ _ same)⟩

/-- ST I. 111.4, arg. 3 A natural stimulus with a further cause. -/
theorem the_usual_role_of_the_sensible_object_can_remain_while_another_agent_changes_what_is_presented_to_the_organ
    (Agent Object : Type)
    (helper : Agent)
    (surface : Object)
    (presents : Agent → Object → Prop)
    (visible seen : Object → Prop)
    (place : presents helper surface)
    (appearance : visible surface)
    (perception : ∀ a x, presents a x → visible x → seen x)
    (sensory : ∀ x, seen x → visible x)
    : (presents helper surface ∧ seen surface) ∧ (∀ x, seen x → visible x) ∧ ¬ (∀ a x, presents a x → ¬ seen x) := by
  have h := perception _ _ place appearance
  exact ⟨⟨place,h⟩,sensory,fun f => f _ _ place h⟩

/-- ST I. 111.4, s. c. What the two accounts of blindness show. -/
theorem the_search_for_lots_door_and_the_journey_to_samaria_can_persist_despite_a_particular_failure_of_recognition
    (Episode Object : Type)
    (sodom syria : Episode)
    (door prophet : Object)
    (seeks locates : Episode → Object → Prop)
    (navigates : Episode → Prop)
    (house : seeks sodom door ∧ ¬ locates sodom door)
    (army : seeks syria prophet ∧ ¬ locates syria prophet)
    (travel : navigates syria)
    : (seeks sodom door ∧ ¬ locates sodom door) ∧ (navigates syria ∧ ¬ locates syria prophet) ∧ ¬ (∀ e x, seeks e x → ¬ locates e x → ¬ navigates e) := by
  exact ⟨house,⟨travel,army.2⟩,fun f => f _ _ army.1 army.2 travel⟩

/-- ST I. 111.4, co. Where a sensory change originates. -/
theorem a_changed_object_and_a_changed_organ_can_each_alter_sensation_while_only_one_requires_a_change_in_the_external_object
    (Event : Type)
    (outward inward : Event)
    (presents changesOrgan alters changesObject : Event → Prop)
    (object : presents outward)
    (instrument : changesOrgan inward)
    (fromOutside : ∀ e, presents e → alters e)
    (fromInside : ∀ e, changesOrgan e → alters e)
    (difference : changesObject outward ∧ ¬ changesObject inward)
    : (alters outward ∧ alters inward) ∧ outward ≠ inward ∧ ¬ (∀ e, alters e → changesObject e) := by
  have h := sense_can_be_affected_by_an_object_or_by_the_organs_condition Event outward inward presents changesOrgan alters object instrument fromOutside fromInside
  exact ⟨h,fun e => difference.2 (e ▸ difference.1),fun f => difference.2 (f _ h.2)⟩

/-- ST I. 111.4, co. A sick person tasting two foods. -/
theorem the_tongues_uniform_bitter_response_prevents_recovery_of_the_foods_actual_taste_from_that_response_alone
    (Kind Appearance : Type)
    (sweet bitter : Kind)
    (bite : Appearance)
    (seems : Kind → Appearance)
    (different : sweet ≠ bitter)
    (uniform : seems sweet = bite ∧ seems bitter = bite)
    : (seems sweet = seems bitter) ∧ ¬ (∃ recover : Appearance → Kind, (∀ x, recover (seems x) = x)) := by
  have same := uniform.1.trans uniform.2.symm
  exact ⟨same,a_fixed_bitter_taste_or_a_coloured_glass_can_obscure_a_difference_in_what_is_presented Kind Appearance sweet bitter seems different same⟩

/-- ST I. 111.4, ad 1 The internal prerequisite remains necessary. -/
theorem the_external_stimulus_can_be_present_to_a_living_and_a_nonliving_recipient_while_only_one_senses
    (Recipient : Type)
    (eye stone : Recipient)
    (exposed hasFaculty sensing : Recipient → Prop)
    (externalCase : exposed eye ∧ exposed stone)
    (faculty : hasFaculty eye ∧ ¬ hasFaculty stone)
    (exercise : ∀ x, exposed x → hasFaculty x → sensing x)
    (vital : ∀ x, sensing x → hasFaculty x)
    : (sensing eye ∧ exposed stone ∧ ¬ sensing stone) ∧ ¬ (∀ x, exposed x → sensing x) := by
  have n := fun h => faculty.2 (vital _ h)
  exact ⟨⟨exercise _ externalCase.1 faculty.1,externalCase.2,n⟩,fun f => n (f _ externalCase.2)⟩

/-- ST I. 111.4, ad 2 Three operations using organs. -/
theorem the_scope_of_a_bodily_organ_condition_extends_to_nutritive_appetitive_and_sensory_operations_under_the_same_condition
    (Power : Type)
    (nutrition appetite sense intellect : Power)
    (organic canAffect : Power → Prop)
    (organs : organic nutrition ∧ organic appetite ∧ organic sense)
    (influence : ∀ p, organic p → canAffect p)
    (limit : ¬ organic intellect)
    : (canAffect nutrition ∧ canAffect appetite ∧ canAffect sense) ∧ ¬ (∀ p, organic p) := by
  exact ⟨⟨influence _ organs.1,influence _ organs.2.1,influence _ organs.2.2⟩,fun f => limit (f _)⟩

/-- ST I. 111.4, ad 3 A change in the usual course of sensation. -/
theorem a_singular_way_of_changing_perception_can_exceed_the_usual_sensory_route_without_exceeding_the_scope_of_created_power
    (Event : Type)
    (occurrence : Event)
    (ordinary spiritual createdOrder miracle changesSense : Event → Prop)
    (special : ¬ ordinary occurrence)
    (power : spiritual occurrence)
    (bodies : ∀ e, ordinary e → createdOrder e)
    (spirits : ∀ e, spiritual e → createdOrder e)
    (strict : ∀ e, miracle e → ¬ createdOrder e)
    (sensory : changesSense occurrence)
    : (changesSense occurrence ∧ ¬ ordinary occurrence ∧ ¬ miracle occurrence) ∧ ¬ (∀ e, ¬ ordinary e → miracle e) := by
  have h := exceeding_the_scope_of_bodies_can_be_true_of_an_effect_which_fails_the_stricter_test_of_exceeding_all_creation Event occurrence ordinary spiritual createdOrder miracle special power bodies spirits strict
  exact ⟨⟨sensory,special,fun m => strict _ m (spirits _ power)⟩,h.2.2⟩

end Aquinas.Prima
