import Scholasticism.Aquinas.PossessingAFormAndActuallyAttendingToIt

namespace Aquinas.Prima

/-- ST I. 58.2, arg. 1 What the Topics example establishes. -/
theorem the_distinction_between_knowing_and_currently_thinking_does_not_impose_a_maximum_of_one_content_per_act
    (Kind : Type)
    (first second third : Kind)
    (known considered : Kind → Prop)
    (hold : known first ∧ known second ∧ known third)
    (focus : considered first ∧ considered second ∧ ¬ considered third)
    (difference : first ≠ second)
    : ¬ (∀ x, known x → considered x) ∧ ¬ (∀ x y, considered x → considered y → x = y) := by
  exact ⟨fun all => focus.2.2 (all _ hold.2.2),fun only => difference (only _ _ focus.1 focus.2.1)⟩

/-- ST I. 58.2, arg. 2 The figure of a body. -/
theorem one_shape_at_a_time_would_preclude_two_simultaneous_objects_if_each_object_required_a_different_informing_species
    (Person Kind : Type)
    (first second : Person)
    (current : Kind)
    (speciesOf : Person → Kind)
    (attended : Person → Prop)
    (difference : speciesOf first ≠ speciesOf second)
    (oneShape : ∀ x, attended x → speciesOf x = current)
    : ¬ (attended first ∧ attended second) := by
  rintro ⟨a,b⟩
  exact difference ((oneShape _ a).trans (oneShape _ b).symm)

/-- ST I. 58.2, arg. 3 The terminal object of motion. -/
theorem the_uniqueness_of_a_movements_end_excludes_two_ends_only_as_distinct_complete_terms_of_the_same_movement
    (Person Kind : Type)
    (motion : Person)
    (first second : Kind)
    (terminus : Person → Kind)
    (completeEnd : Person → Kind → Prop)
    (unique : ∀ m x, completeEnd m x → x = terminus m)
    (different : first ≠ second)
    : ¬ (completeEnd motion first ∧ completeEnd motion second) := by
  rintro ⟨a,b⟩
  exact different ((unique _ _ a).trans (unique _ _ b).symm)

/-- ST I. 58.2, s. c. Augustine on the day of creation. -/
theorem the_simultaneous_apprehension_of_two_effects_does_not_reverse_the_explanatory_order_of_their_causes
    (Kind : Type)
    (first later : Kind)
    (orderOf timeSeen : Kind → Nat)
    (causes : orderOf first < orderOf later)
    (oneGaze : timeSeen first = timeSeen later)
    : first ≠ later ∧ ¬ (∀ x y, orderOf x < orderOf y → timeSeen x ≠ timeSeen y) := by
  refine ⟨?_,fun separate => separate _ _ causes oneGaze⟩
  intro e
  subst later
  omega

/-- ST I. 58.2, co. Parts of a continuum considered together. -/
theorem two_distinct_parts_of_one_continuum_can_be_apprehended_in_the_same_act_by_apprehending_the_whole
    (Person Kind : Type)
    (first second total : Kind)
    (gaze : Person)
    (partOf : Kind → Kind → Prop)
    (grasps : Person → Kind → Prop)
    (parts : partOf first total ∧ partOf second total)
    (distinct : first ≠ second)
    (whole : grasps gaze total)
    (joint : ∀ a x w, grasps a w → partOf x w → grasps a x)
    : (grasps gaze first ∧ grasps gaze second) ∧ ¬ (∀ x y, grasps gaze x → grasps gaze y → x = y) := by
  have x := joint _ _ _ whole parts.1
  have y := joint _ _ _ whole parts.2
  exact ⟨⟨x,y⟩,fun singleton => distinct (singleton _ _ x y)⟩

/-- ST I. 58.2, co. The subject, the predicate and two things compared. -/
theorem understanding_one_proposition_or_comparison_can_require_grasping_two_distinct_constituents_together
    (Person Kind : Type)
    (act : Person)
    (statement comparison subject predicate left right : Kind)
    (hasConstituent : Kind → Kind → Prop)
    (understands : Person → Kind → Prop)
    (compounds : understands act statement ∧ understands act comparison)
    (terms : hasConstituent statement subject ∧ hasConstituent statement predicate ∧ hasConstituent comparison left ∧ hasConstituent comparison right)
    (grasp : ∀ a w x, understands a w → hasConstituent w x → understands a x)
    : (understands act subject ∧ understands act predicate) ∧ (understands act left ∧ understands act right) := by
  exact ⟨⟨grasp _ _ _ compounds.1 terms.1,grasp _ _ _ compounds.1 terms.2.1⟩,grasp _ _ _ compounds.2 terms.2.2.1,grasp _ _ _ compounds.2 terms.2.2.2⟩

/-- ST I. 58.2, co. Seeing together what is seen in the Word. -/
theorem the_one_medium_in_which_two_objects_are_known_can_unite_their_cognition_without_including_every_possible_object
    (Person Kind : Type)
    (first second undisclosed : Person)
    (word : Kind)
    (inWord : Person → Prop)
    (through : Person → Kind → Prop)
    (actOf : Kind → Nat)
    (seenIn : Person → Nat → Prop)
    (objects : inWord first ∧ inWord second)
    (withheld : ¬ inWord undisclosed)
    (medium : ∀ x, inWord x → through x word)
    (gaze : ∀ x f, through x f → seenIn x (actOf f))
    : (∃ a, seenIn first a ∧ seenIn second a) ∧ ¬ (∀ x, inWord x) := by
  have k := one_form_can_unite_several_objects_in_an_act Person Kind Nat word inWord through actOf seenIn medium gaze first second objects.1 objects.2
  exact ⟨k,fun all => withheld (all _)⟩

/-- ST I. 58.2, co. The qualification in On the Trinity. -/
theorem augustines_possible_single_future_gaze_would_still_leave_the_formed_creature_distinct_from_divine_simplicity
    (Kind : Type)
    (created divine : Kind)
    (canBeFormed singleGaze : Kind → Prop)
    (creature : canBeFormed created)
    (simplicity : ¬ canBeFormed divine)
    : created ≠ divine ∧ (singleGaze created → ¬ (∀ x, singleGaze x → ¬ canBeFormed x)) := by
  exact ⟨fun e => simplicity (e ▸ creature),fun g infers => infers _ g creature⟩

/-- ST I. 58.2, ad 1 Many considered as one. -/
theorem one_understood_whole_can_contain_two_distinct_contents_without_two_wholes_being_understood
    (Kind : Type)
    (whole first second : Kind)
    (isWhole included seen : Kind → Prop)
    (one : isWhole whole ∧ (∀ x, isWhole x → x = whole))
    (contents : included first ∧ included second ∧ first ≠ second)
    (grasp : ∀ x, included x → seen x)
    : (∀ x, isWhole x → x = whole) ∧ (∃ x y, seen x ∧ seen y ∧ x ≠ y) := by
  exact ⟨one.2,first,second,grasp _ contents.1,grasp _ contents.2.1,contents.2.2⟩

/-- ST I. 58.2, ad 2 The positive use of the shape analogy. -/
theorem one_outline_shared_by_two_different_bodies_can_serve_as_the_form_of_a_third_bodys_likeness_to_both
    (Person Kind : Type)
    (exemplar first second : Person)
    (outline : Person → Kind)
    (similar : Person → Person → Prop)
    (shapes : outline exemplar = outline first ∧ outline exemplar = outline second)
    (relation : ∀ x y, outline x = outline y → similar x y)
    (objects : first ≠ second)
    : (similar exemplar first ∧ similar exemplar second) ∧ (outline first = outline second ∧ first ≠ second) := by
  exact ⟨⟨relation _ _ shapes.1,relation _ _ shapes.2⟩,shapes.1.symm.trans shapes.2,objects⟩

/-- ST I. 58.2, ad 3 The cross-reference back to the first reply. -/
theorem the_reply_from_one_whole_applies_to_two_parts_belonging_to_one_terminal_object_of_cognition
    (Kind : Type)
    (endObject a b : Kind)
    (terminal part reached : Kind → Prop)
    (one : terminal endObject ∧ (∀ x, terminal x → x = endObject))
    (contents : part a ∧ part b ∧ a ≠ b)
    (reachesParts : ∀ x, part x → reached x)
    : (∀ x, terminal x → x = endObject) ∧ (∃ x y, reached x ∧ reached y ∧ x ≠ y) := by
  exact one_understood_whole_can_contain_two_distinct_contents_without_two_wholes_being_understood Kind endObject a b terminal part reached one contents reachesParts

end Aquinas.Prima
