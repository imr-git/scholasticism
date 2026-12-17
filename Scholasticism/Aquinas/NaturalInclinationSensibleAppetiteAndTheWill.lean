import Scholasticism.Aquinas.TheObjectAndTheMediumOfMorningAndEveningKnowledge
import Scholasticism.Lombard.CreatedVestigeArguments

namespace Aquinas.Prima

/-- ST I. 59.1, arg. 1 Wish and calculation in Aristotle. -/
theorem placing_wish_in_the_human_calculative_power_excludes_angelic_will_only_if_wishing_always_requires_discourse
    (Person : Type)
    (angel human : Person)
    (discursive wishes : Person → Prop)
    (humanCase : discursive human ∧ wishes human)
    (angelicMode : ¬ discursive angel)
    (necessity : ∀ x, wishes x → discursive x)
    : ¬ wishes angel ∧ angel ≠ human := by
  exact ⟨fun w => angelicMode (necessity _ w),fun e => angelicMode (e.symm ▸ humanCase.1)⟩

/-- ST I. 59.1, arg. 2 The restriction to what is lacking. -/
theorem perfect_possession_precludes_appetite_only_under_a_definition_that_restricts_every_act_of_appetite_to_an_absent_good
    (Kind : Type)
    (willed possessed : Kind → Prop)
    (fullness : ∀ g, willed g → possessed g)
    (definitionOfSeeking : ∀ g, willed g → ¬ possessed g)
    : ¬ (∃ g, willed g) := by
  rintro ⟨g,w⟩
  exact definitionOfSeeking _ w (fullness _ w)

/-- ST I. 59.1, arg. 3 An object that moves appetite. -/
theorem a_moved_mover_could_not_be_in_an_incorporeal_subject_if_every_movement_of_willing_were_a_bodily_change
    (Person : Type)
    (angel : Person)
    (wills movedByGood bodilyChange : Person → Prop)
    (desire : ∀ x, wills x → movedByGood x)
    (transfer : ∀ x, movedByGood x → bodilyChange x)
    (immaterial : ¬ bodilyChange angel)
    : ¬ wills angel ∧ ¬ movedByGood angel := by
  have n := fun m => immaterial (transfer _ m)
  exact ⟨fun w => n (desire _ w),n⟩

/-- ST I. 59.1, s. c. Memory, understanding and will. -/
theorem augustines_three_related_faculties_can_belong_to_one_mind_while_the_transfer_to_an_angel_uses_a_separate_premise_about_the_image
    (Person Kind : Type)
    (memory intellect will : Kind)
    (human angel : Person)
    (god : Kind)
    (bearer : Kind → Person)
    (objectOf : Kind → Kind)
    (capable image hasWill : Person → Prop)
    (different : memory ≠ intellect)
    (one : bearer memory = human ∧ bearer intellect = human ∧ bearer will = human)
    (endObject : objectOf memory = god ∧ objectOf intellect = god ∧ objectOf will = god)
    (angelic : capable angel)
    (likeness : ∀ x, capable x → image x)
    (threePowers : ∀ x, image x → hasWill x)
    : (bearer will = human ∧ ¬ (∀ f g, objectOf f = objectOf g → f = g)) ∧ hasWill angel := by
  have h := Lombard.the_powers_by_which_one_mind_remembers_contemplates_and_loves_can_reach_one_divine_object memory intellect will human god bearer objectOf different one endObject
  exact ⟨⟨h.2.2.2,h.2.2.1⟩,threePowers _ (likeness _ angelic)⟩

/-- ST I. 59.1, co. Three inclinations to the good. -/
theorem a_plant_a_sensing_animal_and_an_intellect_differ_in_how_the_good_toward_which_they_tend_is_apprehended
    (Person : Type)
    (plant animal angel : Person)
    (inclined apprehends understandsGood : Person → Prop)
    (plantLife : inclined plant ∧ ¬ apprehends plant)
    (sense : apprehends animal ∧ ¬ understandsGood animal)
    (intellect : understandsGood angel)
    (cognitive : ∀ x, understandsGood x → apprehends x)
    : (plant ≠ animal ∧ animal ≠ angel ∧ plant ≠ angel) ∧ ¬ (∀ x, apprehends x → understandsGood x) := by
  refine ⟨⟨fun e => plantLife.2 (e.symm ▸ sense.1),fun e => sense.2 (e.symm ▸ intellect),fun e => plantLife.2 (e.symm ▸ cognitive _ intellect)⟩,?_⟩
  exact fun all => sense.2 (all _ sense.1)

/-- ST I. 59.1, co. Intellectual appetite. -/
theorem the_universal_account_of_good_can_range_over_distinct_desirable_objects_without_requiring_an_actually_exercised_choice_of_every_good
    (Person Kind : Type)
    (angel : Person)
    (first second : Kind)
    (angelic knowsUniversal inclined hasWill : Person → Prop)
    (good chosen : Kind → Prop)
    (being : angelic angel)
    (intellect : ∀ x, angelic x → knowsUniversal x)
    (appetite : ∀ x, knowsUniversal x → inclined x)
    (definitionOfWill : ∀ x, inclined x → hasWill x)
    (objects : good first ∧ chosen first ∧ good second ∧ ¬ chosen second)
    : hasWill angel ∧ first ≠ second ∧ ¬ (∀ x, good x → chosen x) := by
  have w := intellectual_appetite_in_angels Person angelic knowsUniversal inclined hasWill intellect appetite definitionOfWill angel being
  exact ⟨w,fun e => objects.2.2.2 (e ▸ objects.2.1),fun all => objects.2.2.2 (all _ objects.2.2.1)⟩

/-- ST I. 59.1, ad 1 Intuition and discursive reason. -/
theorem two_modes_of_reaching_the_same_universal_good_need_not_correspond_to_two_different_kinds_of_appetite
    (Person Kind : Type)
    (human angel : Person)
    (route objectOf appetiteKind : Person → Kind)
    (difference : route human ≠ route angel)
    (universal : objectOf human = objectOf angel)
    (specification : ∀ x y, objectOf x = objectOf y → appetiteKind x = appetiteKind y)
    : appetiteKind human = appetiteKind angel ∧ ¬ (∀ x y, route x ≠ route y → appetiteKind x ≠ appetiteKind y) := by
  have a := specification _ _ universal
  exact ⟨a,fun all => all _ _ difference a⟩

/-- ST I. 59.1, ad 2 What gives a power its name. -/
theorem the_source_of_a_name_does_not_fix_its_whole_extension_for_either_a_stone_or_an_appetitive_power
    (Person Kind : Type)
    (obstacle : Person)
    (possessed : Kind)
    (hurts stone : Person → Prop)
    (appetitive absent : Kind → Prop)
    (origin : hurts obstacle ∧ ¬ stone obstacle)
    (delight : appetitive possessed ∧ ¬ absent possessed)
    : ¬ (∀ x, hurts x ↔ stone x) ∧ ¬ (∀ x, appetitive x → absent x) := by
  have n := something_that_hurts_a_foot_without_being_a_stone_disproves_the_proposed_equivalence_of_meaning Person obstacle hurts stone origin
  exact ⟨n,fun all => delight.2 (all _ delight.1)⟩

/-- ST I. 59.1, ad 3 Motion as an act of the complete. -/
theorem the_exercise_of_will_can_be_called_motion_even_when_its_immanent_end_is_already_attained
    (Kind : Type)
    (willing building : Kind)
    (motion attained : Kind → Prop)
    (act : motion willing ∧ attained willing)
    (process : motion building ∧ ¬ attained building)
    : willing ≠ building ∧ ¬ (∀ x, motion x → ¬ attained x) := by
  have k := a_complete_exercise_called_movement_need_not_be_a_process_still_awaiting_its_end Kind willing building motion attained act process
  exact ⟨k.1,k.2.1⟩

end Aquinas.Prima
