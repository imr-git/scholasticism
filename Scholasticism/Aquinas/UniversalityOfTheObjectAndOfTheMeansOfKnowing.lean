import Mathlib.Data.Finset.Card
import Scholasticism.Aquinas.ACommonExemplarAndTheOriginOfAnIntelligibleForm

namespace Aquinas.Prima

/-- ST I. 55.3, arg. 1 Must a universal be abstracted?. -/
theorem the_identification_of_every_universal_with_an_abstraction_would_exclude_any_universal_connatural_form
    (Kind : Type)
    (universal abstracted angelic : Kind → Prop)
    (identity : ∀ f, universal f → abstracted f)
    (natural : ∀ f, angelic f → ¬ abstracted f)
    : (∀ f, angelic f → ¬ universal f) ∧ ¬ (∃ f, angelic f ∧ universal f) := by
  have n := fun f a u => natural f a (identity f u)
  exact ⟨n,fun h => by obtain ⟨f,a,u⟩ := h; exact n f a u⟩

/-- ST I. 55.3, arg. 2 The inversion of intellectual rank. -/
theorem the_objection_from_lesser_detail_depends_on_equating_universality_of_the_means_with_ignorance_of_specific_differences
    (Kind : Type)
    (high low : Kind)
    (universalMeans genericOnly : Kind → Prop)
    (detail : Kind → Nat)
    (breadth : universalMeans high)
    (transfer : ∀ a, universalMeans a → genericOnly a)
    (defect : ∀ a, genericOnly a → detail a < detail low)
    (rank : detail low ≤ detail high)
    : False := by
  have d := defect _ (transfer _ breadth)
  omega

/-- ST I. 55.3, arg. 3 The adequacy required of a proper account. -/
theorem if_a_proper_representation_had_to_be_exclusive_to_one_object_no_single_form_could_be_proper_to_two_distinct_objects
    (Person Kind : Type)
    (first second : Person)
    (form : Kind)
    (proper : Kind → Person → Prop)
    (distinct : first ≠ second)
    (exclusive : ∀ f x y, proper f x → proper f y → x = y)
    : ¬ (proper form first ∧ proper form second) ∧ (proper form first → ¬ proper form second) := by
  have n := fun h : proper form first ∧ proper form second => distinct (exclusive _ _ _ h.1 h.2)
  exact ⟨n,fun x y => n ⟨x,y⟩⟩

/-- ST I. 55.3, s. c. The Cherubim and lower orders. -/
theorem the_lower_orders_partial_participation_in_wisdom_is_compatible_with_wisdom_being_common_to_all_intelligences
    (Kind : Type)
    (cherub lower : Kind)
    (receivesWisdom : Kind → Prop)
    (grade : Kind → Nat)
    (participation : receivesWisdom cherub ∧ receivesWisdom lower)
    (degrees : grade lower < grade cherub)
    : (receivesWisdom lower ∧ receivesWisdom cherub) ∧ ¬ (∀ x y, receivesWisdom x → receivesWisdom y → grade x = grade y) := by
  exact ⟨⟨participation.2,participation.1⟩,fun all => (Nat.ne_of_lt degrees) (all _ _ participation.2 participation.1)⟩

/-- ST I. 55.3, s. c. Forms in the Book of Causes. -/
theorem the_form_present_in_an_inferior_intelligence_in_a_divided_mode_can_share_its_contents_with_a_more_unified_presentation
    (Person Kind : Type)
    (first second : Person)
    (high lowA lowB : Kind)
    (represents : Kind → Person → Prop)
    (nestedIn : Kind → Kind → Prop)
    (division : lowA ≠ lowB)
    (inclusion : nestedIn lowA high ∧ nestedIn lowB high)
    (contents : represents lowA first ∧ represents lowB second)
    (transfer : ∀ n u x, nestedIn n u → represents n x → represents u x)
    : (represents high first ∧ represents high second) ∧ (∃ f g, f ≠ g ∧ nestedIn f high ∧ nestedIn g high) := by
  have r := a_more_universal_species_can_cover_multiple_objects Person Kind first second high lowA lowB represents nestedIn inclusion contents transfer
  exact ⟨r,lowA,lowB,division,inclusion⟩

/-- ST I. 55.3, co. A finite consequence of the comparison. -/
theorem fewer_forms_than_distinguishable_objects_force_some_one_form_to_serve_for_two_different_objects
    (objects forms : Finset Nat)
    (representsBy : Nat → Nat)
    (fewer : forms.card < objects.card)
    (range : ∀ x, x ∈ objects → representsBy x ∈ forms)
    : ∃ x y, x ∈ objects ∧ y ∈ objects ∧ x ≠ y ∧ representsBy x = representsBy y := by
  obtain ⟨x,hx,y,hy,n,same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to fewer range
  exact ⟨x,y,hx,hy,n,same⟩

/-- ST I. 55.3, co. When breadth increases for both forms. -/
theorem a_shared_form_strictly_enlarges_the_range_of_each_of_two_narrower_forms_when_each_has_a_distinguishing_object
    (Person Kind : Type)
    (first second : Person)
    (broad narrowA narrowB : Kind)
    (represents : Kind → Person → Prop)
    (nestedIn : Kind → Kind → Prop)
    (inclusions : nestedIn narrowA broad ∧ nestedIn narrowB broad)
    (marks : represents narrowA first ∧ represents narrowB second)
    (exclusive : ¬ represents narrowA second ∧ ¬ represents narrowB first)
    (transfer : ∀ n u x, nestedIn n u → represents n x → represents u x)
    : ((∀ x, represents narrowA x → represents broad x) ∧ (∃ x, represents broad x ∧ ¬ represents narrowA x)) ∧ ((∀ x, represents narrowB x → represents broad x) ∧ (∃ x, represents broad x ∧ ¬ represents narrowB x)) := by
  have r := a_more_universal_species_can_cover_multiple_objects Person Kind first second broad narrowA narrowB represents nestedIn inclusions marks transfer
  exact ⟨⟨fun x => transfer _ _ x inclusions.1,second,r.2,exclusive.1⟩,fun x => transfer _ _ x inclusions.2,first,r.1,exclusive.2⟩

/-- ST I. 55.3, co. The student who needs the details explained. -/
theorem a_student_who_can_draw_two_consequences_from_one_principle_can_receive_the_same_instructions_in_fewer_steps
    (Person Kind : Type)
    (strong needingDetail : Person)
    (principle left right : Kind)
    (derives : Person → Kind → Kind → Prop)
    (taught : Person → Kind → Prop)
    (few : taught strong principle ∧ derives strong principle left ∧ derives strong principle right)
    (many : taught needingDetail left ∧ taught needingDetail right)
    (needs : ¬ derives needingDetail principle right)
    : (∃ p, taught strong p ∧ derives strong p left ∧ derives strong p right) ∧ (taught needingDetail left ∧ taught needingDetail right) ∧ strong ≠ needingDetail := by
  exact ⟨⟨_,few⟩,many,fun e => needs (e ▸ few.2.2)⟩

/-- ST I. 55.3, ad 1 Three orders for a universal. -/
theorem a_form_prior_in_the_order_of_nature_need_not_be_prior_as_a_cause_of_the_things_known
    (Kind : Type)
    (divine angelic : Kind)
    (priorInNature causesObject abstracted : Kind → Prop)
    (word : priorInNature divine ∧ causesObject divine)
    (creature : priorInNature angelic ∧ ¬ causesObject angelic ∧ ¬ abstracted angelic)
    : (divine ≠ angelic ∧ ¬ abstracted angelic) ∧ ¬ (∀ f, priorInNature f → causesObject f) := by
  exact ⟨⟨fun e => creature.2.1 (e ▸ word.2),creature.2.2⟩,fun all => creature.2.1 (all _ creature.1)⟩

/-- ST I. 55.3, ad 2 The object known only in general. -/
theorem recognizing_a_human_only_as_an_animal_does_not_supply_the_specific_difference_needed_to_distinguish_the_human_from_another_animal
    (Person Kind : Type)
    (human otherAnimal : Person)
    (genus difference : Person → Kind)
    (animality : genus human = genus otherAnimal)
    (specific : difference human ≠ difference otherAnimal)
    : ¬ (∃ decode : Kind → Kind, decode (genus human) = difference human ∧ decode (genus otherAnimal) = difference otherAnimal) := by
  exact a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind human otherAnimal genus difference animality specific

/-- ST I. 55.3, ad 2 Universality of the means. -/
theorem one_universal_means_can_supply_two_distinct_proper_answers_when_its_application_is_indexed_to_the_object
    (Person Kind : Type)
    (first second : Person)
    (medium : Kind)
    (applyTo : Kind → Person → Kind)
    (proper : Person → Kind)
    (accuracy : applyTo medium first = proper first ∧ applyTo medium second = proper second)
    (differs : proper first ≠ proper second)
    : applyTo medium first ≠ applyTo medium second ∧ ¬ (∃ value, value = proper first ∧ value = proper second) := by
  exact ⟨fun e => differs (accuracy.1.symm.trans (e.trans accuracy.2)),fun h => by obtain ⟨_,l,r⟩ := h; exact differs (l.symm.trans r)⟩

/-- ST I. 55.3, ad 3 The lion, the fox and the human comparison. -/
theorem the_lions_boldness_and_the_foxs_caution_can_exemplify_different_restricted_aspects_of_one_more_comprehensive_prudence
    (Person Kind : Type)
    (lion fox : Person)
    (exemplar participation : Person → Kind)
    (readingOf : Kind → Kind)
    (common : exemplar lion = exemplar fox)
    (aspects : participation lion ≠ participation fox)
    (faithful : ∀ i j, readingOf i = readingOf j → i = j)
    : (exemplar lion = exemplar fox ∧ readingOf (participation lion) ≠ readingOf (participation fox)) ∧ lion ≠ fox := by
  have h := two_ways_of_imitating_one_exemplar_can_yield_different_proper_accounts Person Kind lion fox exemplar participation readingOf common aspects faithful
  exact ⟨h,fun e => aspects (congrArg participation e)⟩

end Aquinas.Prima
