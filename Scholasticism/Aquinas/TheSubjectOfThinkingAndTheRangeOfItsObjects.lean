import Scholasticism.Aquinas.TheFirstPrincipleOfLifeAndTheInstrumentsOfItsActs

namespace Aquinas.Prima

/-- ST I. 75.2, arg. 1 Which subsistent is called this something?. -/
theorem reserving_this_particular_thing_to_the_complete_composite_rules_out_the_soul_under_that_description
    (Kind : Type)
    (soul human : Kind)
    (complete subsists : Kind → Prop)
    (composite : complete human)
    (part : ¬ complete soul)
    (restriction : ∀ x, subsists x → complete x)
    : human ≠ soul ∧ ¬ subsists soul := by
  exact ⟨fun e => part (e ▸ composite),fun h => part (restriction _ h)⟩

/-- ST I. 75.2, arg. 2 Weaving and thinking. -/
theorem withholding_all_operations_from_the_soul_would_exclude_subsistence_if_every_subsistent_has_an_operation
    (Person Kind : Type)
    (soul : Person)
    (subsists : Person → Prop)
    (exercises : Person → Kind → Prop)
    (subject : ∀ x, subsists x → (∃ f, exercises x f))
    (denied : ∀ f, ¬ exercises soul f)
    : ¬ subsists soul ∧ ¬ (∃ f, exercises soul f) := by
  have n : ¬ (∃ f, exercises soul f) := fun ⟨f,h⟩ => denied _ h
  exact ⟨fun h => n (subject _ h),n⟩

/-- ST I. 75.2, arg. 3 The phantasm as a bodily condition. -/
theorem requiring_a_bodily_image_for_every_human_understanding_would_exclude_subsistence_if_every_such_requirement_were_organic_execution
    (Kind : Type)
    (thinking needsImage usesBody independentlyExercised : Kind → Prop)
    (subsists : Prop)
    (range : ∀ f, thinking f → needsImage f)
    (bodily : ∀ f, needsImage f → usesBody f)
    (excludes : ∀ f, usesBody f → ¬ independentlyExercised f)
    (operation : subsists → (∃ f, thinking f ∧ independentlyExercised f))
    : (∀ f, thinking f → usesBody f) ∧ ¬ subsists := by
  have h := fun f x => bodily f (range f x)
  exact ⟨h,fun s => (operation s).elim fun f pair => excludes f (h f pair.1) pair.2⟩

/-- ST I. 75.2, s. c. Augustine on self-presence and bodily images. -/
theorem requiring_an_image_in_ones_conception_of_the_mind_does_not_add_extension_to_the_mind_itself
    (Kind : Type)
    (mind : Kind)
    (presentToItself imaginedWithBulk bodily : Kind → Prop)
    (awareness : presentToItself mind)
    (addition : imaginedWithBulk mind)
    (reality : ¬ bodily mind)
    : (presentToItself mind ∧ imaginedWithBulk mind ∧ ¬ bodily mind) ∧ ¬ (∀ x, imaginedWithBulk x → bodily x) := by
  exact ⟨⟨awareness,addition,reality⟩,fun all => reality (all _ addition)⟩

/-- ST I. 75.2, co. Two examples of determination in a receiver. -/
theorem a_fixed_bitter_taste_or_a_coloured_glass_can_obscure_a_difference_in_what_is_presented
    (Kind Person : Type)
    (sweet bitter : Kind)
    (appearance : Kind → Person)
    (distinct : sweet ≠ bitter)
    (obscured : appearance sweet = appearance bitter)
    : ¬ (∃ recover : Person → Kind, (∀ x, recover (appearance x) = x)) := by
  intro ⟨recover,correct⟩
  exact distinct ((correct _).symm.trans ((congrArg recover obscured).trans (correct _)))

/-- ST I. 75.2, co. The range of the intellect. -/
theorem knowing_every_bodily_nature_excludes_both_a_determinate_bodily_organ_and_a_bodily_intellect_under_the_obstruction_principle
    (Person Kind : Type)
    (mind : Person)
    (bodily byOrgan : Person → Prop)
    (canKnow : Person → Kind → Prop)
    (universal : ∀ x, canKnow mind x)
    (obstruction : ∀ p, bodily p ∨ byOrgan p → (∃ x, ¬ canKnow p x))
    : ¬ bodily mind ∧ ¬ byOrgan mind := by
  have no : ¬ (bodily mind ∨ byOrgan mind) := fun h => (obstruction _ h).elim fun x barred => barred (universal _)
  exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩

/-- ST I. 75.2, co. Operation follows the manner of being. -/
theorem the_way_of_operating_supports_subsistence_when_intellect_has_an_act_which_the_body_does_not_share_as_its_organ
    (Person Kind : Type)
    (mind : Person)
    (bodily byOrgan ownAct subsists : Person → Prop)
    (canKnow : Person → Kind → Prop)
    (universal : ∀ x, canKnow mind x)
    (obstruction : ∀ p, bodily p ∨ byOrgan p → (∃ x, ¬ canKnow p x))
    (properAct : ∀ p, ¬ byOrgan p → ownAct p)
    (being : ∀ p, ownAct p → subsists p)
    : ¬ bodily mind ∧ ownAct mind ∧ subsists mind := by
  have h := knowing_every_bodily_nature_excludes_both_a_determinate_bodily_organ_and_a_bodily_intellect_under_the_obstruction_principle Person Kind mind bodily byOrgan canKnow universal obstruction
  have act := properAct _ h.2
  exact ⟨h.1,act,being _ act⟩

/-- ST I. 75.2, ad 1 Two senses of this something. -/
theorem a_part_with_its_own_subsistence_still_falls_short_of_completeness_in_the_human_species
    (Kind : Type)
    (soul : Kind)
    (subsists fitted part complete : Kind → Prop)
    (alone : subsists soul)
    (forUnion : fitted soul)
    (status : ∀ x, fitted x → part x)
    (completion : ∀ x, part x → ¬ complete x)
    : (subsists soul ∧ part soul ∧ ¬ complete soul) ∧ ¬ (∀ x, subsists x → complete x) := by
  have p := status _ forUnion
  have n := completion _ p
  exact ⟨⟨alone,p,n⟩,fun all => n (all _ alone)⟩

/-- ST I. 75.2, ad 2 Who sees and who understands?. -/
theorem an_operation_assigned_to_the_person_through_a_part_can_also_be_predicated_derivatively_of_that_part
    (Kind : Type)
    (eye heat : Kind)
    (byMeans partActs : Kind → Prop)
    (instruments : byMeans eye ∧ byMeans heat)
    (attribution : partActs eye ∧ ¬ partActs heat)
    : (eye ≠ heat ∧ byMeans eye ∧ byMeans heat) ∧ ¬ (∀ x, byMeans x → partActs x) := by
  exact ⟨⟨fun e => attribution.2 (e ▸ attribution.1),instruments⟩,fun all => attribution.2 (all _ instruments.2)⟩

/-- ST I. 75.2, ad 3 The phantasm as an object for intellect. -/
theorem a_subsistent_animal_needing_an_external_sensible_object_refutes_the_inference_from_object_dependence_to_nonsubsistence
    (Person Kind : Type)
    (animal : Person)
    (colour : Kind)
    (subsists : Person → Prop)
    (needsExternal : Person → Kind → Prop)
    (subject : subsists animal)
    (sense : needsExternal animal colour)
    : (∃ p x, subsists p ∧ needsExternal p x) ∧ ¬ (∀ p x, needsExternal p x → ¬ subsists p) := by
  exact ⟨⟨animal,colour,subject,sense⟩,fun all => all _ _ sense subject⟩

end Aquinas.Prima
