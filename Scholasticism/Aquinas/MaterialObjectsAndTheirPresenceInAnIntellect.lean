import Scholasticism.Aquinas.NaturalKnowledgeByACreatedImageAndTheVisionOfGod

namespace Aquinas.Prima

/-- ST I. 57.1, arg. 1 What perfects an intellect?. -/
theorem a_lower_object_is_excluded_only_if_knowing_it_requires_its_natural_substance_to_perfect_the_higher_knower
    (Kind : Type)
    (material known perfectsBySubstance : Kind → Prop)
    (inferior : ∀ x, material x → ¬ perfectsBySubstance x)
    (requirement : ∀ x, known x → perfectsBySubstance x)
    : (∀ x, material x → ¬ known x) ∧ ¬ (∃ x, material x ∧ known x) := by
  have n := fun x m k => inferior x m (requirement x k)
  exact ⟨n,fun h => by obtain ⟨x,m,k⟩ := h; exact n x m k⟩

/-- ST I. 57.1, arg. 2 The inference from the gloss on the third heaven. -/
theorem identifying_intellectual_vision_with_substantial_presence_would_leave_an_immaterial_knower_no_route_to_material_objects
    (Kind : Type)
    (material intellectual imaginary sensory known subsistsInMind : Kind → Prop)
    (corporeal : ∀ x, material x → ¬ subsistsInMind x)
    (restricted : ∀ x, intellectual x → subsistsInMind x)
    (angel : ∀ x, ¬ imaginary x ∧ ¬ sensory x)
    (ways : ∀ x, known x → intellectual x ∨ imaginary x ∨ sensory x)
    : ∀ x, material x → ¬ known x := by
  intro x m k
  rcases ways x k with i | v | s
  · exact corporeal _ m (restricted _ i)
  · exact (angel _).1 v
  · exact (angel _).2 s

/-- ST I. 57.1, arg. 2 Augustine’s example behind the gloss. -/
theorem the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention
    (Kind : Type)
    (letters neighbour love : Kind)
    (presentToEye pictured understood : Kind → Prop)
    (reading : presentToEye letters)
    (absentNeighbour : ¬ presentToEye neighbour ∧ pictured neighbour)
    (loveItself : understood love ∧ ¬ pictured love)
    : (letters ≠ neighbour ∧ neighbour ≠ love) ∧ ¬ (∀ x, understood x → pictured x) ∧ ¬ (∀ x, pictured x → presentToEye x) := by
  exact ⟨⟨fun e => absentNeighbour.1 (e ▸ reading),fun e => loveItself.2 (e ▸ absentNeighbour.2)⟩,fun all => loveItself.2 (all _ loveItself.1),fun all => absentNeighbour.1 (all _ absentNeighbour.2)⟩

/-- ST I. 57.1, arg. 3 Potential intelligibility and an overlooked medium. -/
theorem the_absence_of_sense_and_imagination_excludes_knowledge_of_materials_only_if_their_mode_in_nature_exhausts_the_sources_of_intelligibility
    (Kind : Type)
    (material actualInNature sensed pictured known : Kind → Prop)
    (objects : ∀ x, material x → ¬ actualInNature x)
    (intellectOnly : ∀ x, ¬ sensed x ∧ ¬ pictured x)
    (requirement : ∀ x, known x → actualInNature x ∨ sensed x ∨ pictured x)
    : ¬ (∃ x, material x ∧ known x) := by
  rintro ⟨x,m,k⟩
  exact (requirement _ k).elim (objects _ m) (fun i => i.elim (intellectOnly _).1 (intellectOnly _).2)

/-- ST I. 57.1, s. c. The force of the comparison of powers. -/
theorem an_inclusion_of_the_objects_of_human_intellect_in_angelic_range_transfers_the_material_witness_without_transferring_a_human_faculty
    (Kind : Type)
    (thing : Kind)
    (material human angelic byHumanAbstraction byAngelicAbstraction : Kind → Prop)
    (humanCase : material thing ∧ human thing)
    (orderOfPower : ∀ x, human x → angelic x)
    (humanWay : byHumanAbstraction thing)
    (angelicWay : ¬ byAngelicAbstraction thing)
    : (material thing ∧ angelic thing) ∧ ¬ (∀ x, byHumanAbstraction x → byAngelicAbstraction x) := by
  exact ⟨⟨humanCase.1,orderOfPower _ humanCase.2⟩,fun transfer => angelicWay (transfer _ humanWay)⟩

/-- ST I. 57.1, co. Three levels of presence. -/
theorem a_unified_divine_exemplar_and_many_received_angelic_forms_can_represent_the_same_material_objects_under_different_modes
    (Person Kind : Type)
    (first second : Person)
    (divineForm angelicForm : Person → Kind)
    (material : Person → Prop)
    (objects : material first ∧ material second)
    (unity : divineForm first = divineForm second)
    (plurality : angelicForm first ≠ angelicForm second)
    : (∃ x y, material x ∧ material y ∧ divineForm x = divineForm y ∧ angelicForm x ≠ angelicForm y) ∧ first ≠ second := by
  exact ⟨⟨first,second,objects.1,objects.2,unity,plurality⟩,fun e => plurality (congrArg angelicForm e)⟩

/-- ST I. 57.1, co. The mode of the recipient. -/
theorem an_immaterial_receiver_can_know_a_material_nature_through_an_intelligible_form_provided_for_that_object
    (Person Kind : Type)
    (material known : Person → Prop)
    (formOf : Person → Kind)
    (accessible : Kind → Prop)
    (represents : Kind → Person → Prop)
    (pattern : ∀ x, material x → represents (formOf x) x)
    (gift : ∀ x, material x → accessible (formOf x))
    (act : ∀ f x, accessible f → represents f x → known x)
    : ∀ x, material x → known x ∧ (∃ f, accessible f ∧ represents f x) := by
  intro x m
  obtain ⟨f,k,r⟩ := immaterial_knowledge_of_material_objects Person Kind material formOf accessible represents pattern gift x m
  exact ⟨act _ _ k r,f,k,r⟩

/-- ST I. 57.1, ad 1 Object and intrinsic perfection. -/
theorem the_species_can_actualize_the_knower_even_if_the_material_substance_it_represents_cannot_inhere_in_the_knower
    (Kind : Type)
    (species body : Kind)
    (present actualizes : Kind → Prop)
    (represents : Kind → Kind → Prop)
    (form : present species ∧ represents species body)
    (bodyOutside : ¬ present body)
    (formalAct : ∀ x, present x → actualizes x)
    : (actualizes species ∧ represents species body) ∧ species ≠ body ∧ ¬ (∀ x y, actualizes x → represents x y → present y) := by
  have k := formalAct _ form.1
  exact ⟨⟨k,form.2⟩,fun e => bodyOutside (e ▸ form.1),fun all => bodyOutside (all _ _ k form.2)⟩

/-- ST I. 57.1, ad 2 Two senses of presence of an essence. -/
theorem an_essence_present_to_the_intellect_as_known_need_not_have_its_natural_existence_in_that_same_intellect
    (Kind : Type)
    (thing mind : Kind)
    (intellectuallyPresent naturallyPresent seen : Kind → Prop)
    (body : intellectuallyPresent thing ∧ ¬ naturallyPresent thing)
    (internalCase : intellectuallyPresent mind ∧ naturallyPresent mind)
    (intellectualAct : ∀ x, intellectuallyPresent x → seen x)
    : (seen thing ∧ seen mind) ∧ thing ≠ mind ∧ ¬ (∀ x, seen x → naturallyPresent x) := by
  have k := intellectualAct _ body.1
  exact ⟨⟨k,intellectualAct _ internalCase.1⟩,fun e => body.2 (e.symm ▸ internalCase.2),fun all => body.2 (all _ k)⟩

/-- ST I. 57.1, ad 3 Two routes to actual intelligibility. -/
theorem one_material_nature_can_be_known_through_a_humanly_abstracted_form_and_an_angelically_connatural_form
    (Person Kind : Type)
    (human angel : Person)
    (object : Kind)
    (throughAbstraction connatural : Person → Prop)
    (knows : Person → Kind → Prop)
    (humanCase : throughAbstraction human ∧ knows human object)
    (angelicCase : connatural angel ∧ knows angel object)
    (exclusion : ∀ x, connatural x → ¬ throughAbstraction x)
    : (knows human object ∧ knows angel object) ∧ human ≠ angel ∧ ¬ (∀ x, knows x object → throughAbstraction x) := by
  have n := exclusion _ angelicCase.1
  exact ⟨⟨humanCase.2,angelicCase.2⟩,fun e => n (e ▸ humanCase.1),fun all => n (all _ angelicCase.2)⟩

end Aquinas.Prima
