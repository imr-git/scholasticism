import Scholasticism.Aquinas.SeeingABodyAtADistanceAndRecognizingSocrates

namespace Aquinas.Prima

/-- ST I. 85.4, arg. 1 Temporal and operational succession. -/
theorem exclusion_from_a_clock_of_bodily_motion_does_not_remove_the_order_between_two_acts_of_thought
    (Act : Type)
    (first second : Act)
    (earlier : Act → Act → Prop)
    (localMove : Act → Prop)
    (sequenceCase : earlier first second)
    (strict : ∀ x, ¬ earlier x x)
    (nonlocal : ¬ localMove first ∧ ¬ localMove second)
    : first ≠ second ∧ ¬ (∀ x y, earlier x y → localMove x ∨ localMove y) := by
  exact ⟨fun e => strict _ (e ▸ sequenceCase),fun all => (all _ _ sequenceCase).elim nonlocal.1 nonlocal.2⟩

/-- ST I. 85.4, arg. 2 The objector’s apple. -/
theorem the_coexistence_of_colour_and_scent_on_an_apple_uses_two_different_kinds_of_perfection
    (Form Class : Type)
    (colour scent : Form)
    (genus : Form → Class)
    (inFruit : Form → Prop)
    (qualities : inFruit colour ∧ inFruit scent)
    (kindDifference : genus colour ≠ genus scent)
    : (∃ x y, inFruit x ∧ inFruit y ∧ genus x ≠ genus y) ∧ colour ≠ scent := by
  exact ⟨⟨colour,scent,qualities.1,qualities.2,kindDifference⟩,fun e => kindDifference (congrArg genus e)⟩

/-- ST I. 85.4, arg. 3 A whole with several parts. -/
theorem the_wall_and_roof_can_both_be_known_under_the_single_form_of_the_house
    (Kind : Type)
    (wall roof house : Kind)
    (underForm jointly : Kind → Kind → Prop)
    (houseForm : underForm wall house ∧ underForm roof house)
    (different : wall ≠ roof)
    (whole : ∀ f x y, underForm x f → underForm y f → jointly x y)
    : jointly wall roof ∧ (∃ x y, x ≠ y ∧ jointly x y) := by
  have h := wall_and_roof_can_be_understood_under_one_form_of_house Kind wall roof house underForm jointly houseForm different whole
  exact ⟨h.1,⟨wall,roof,different,h.1⟩⟩

/-- ST I. 85.4, arg. 4 The two terms of one difference. -/
theorem a_judgment_of_difference_requires_access_to_both_terms_in_the_act_which_compares_them
    (Act Object : Type)
    (judgmentAct : Act)
    (sweet white : Object)
    (compares : Act → Object → Object → Prop)
    (hasTerm : Act → Object → Prop)
    (difference : compares judgmentAct sweet white)
    (joint : ∀ a x y, compares a x y → hasTerm a x ∧ hasTerm a y)
    (distinctTerms : sweet ≠ white)
    : (hasTerm judgmentAct sweet ∧ hasTerm judgmentAct white) ∧ (∃ x y, x ≠ y ∧ hasTerm judgmentAct x ∧ hasTerm judgmentAct y) := by
  have h := joint _ _ _ difference
  exact ⟨h,⟨sweet,white,distinctTerms,h⟩⟩

/-- ST I. 85.4, s. c. What Topics II.10 establishes. -/
theorem aristotles_test_in_the_topics_refutes_identifying_possession_of_knowledge_with_its_current_exercise
    (Content : Type)
    (music geometry : Content)
    (knows considers : Content → Prop)
    (possessed : knows music ∧ knows geometry)
    (active : considers geometry ∧ ¬ considers music)
    : ¬ (∀ x, knows x ↔ considers x) ∧ (knows music ∧ knows geometry ∧ music ≠ geometry) := by
  exact ⟨fun all => active.2 ((all _).1 possessed.1),possessed.1,possessed.2,fun e => active.2 (e.symm ▸ active.1)⟩

/-- ST I. 85.4, co. The restriction on the act. -/
theorem two_independently_specifying_forms_cannot_both_be_the_unique_current_form_of_one_intellectual_power
    (Object Moment : Type)
    (one two : Object)
    (now : Moment)
    (attends : Object → Moment → Prop)
    (current : Moment → Object)
    (species : Object → Object)
    (different : species one ≠ species two)
    (unique : ∀ x t, attends x t → species x = current t)
    : ¬ (attends one now ∧ attends two now) ∧ (attends one now → ¬ attends two now) := by
  have h := distinct_simultaneous_intelligibles_require_a_common_form Object Moment one two now attends current species different unique
  exact ⟨h,fun a b => h ⟨a,b⟩⟩

/-- ST I. 85.4, co. The divine case. -/
theorem the_one_divine_essence_gives_the_divine_example_a_common_medium_across_distinct_objects
    (Person Kind : Type)
    (one two : Person)
    (essence : Kind)
    (seen : Person → Prop)
    (medium likenessIn : Person → Kind → Prop)
    (joined : Kind → Prop)
    (together : Person → Person → Prop)
    (union : joined essence)
    (exemplars : ∀ x, seen x → likenessIn x essence)
    (presence : ∀ x f, likenessIn x f → joined f → medium x f)
    (oneAct : ∀ f x y, medium x f → medium y f → together x y)
    (instances : seen one ∧ seen two)
    (distinctObjects : one ≠ two)
    : together one two ∧ (∃ x y, x ≠ y ∧ together x y) := by
  have h := the_one_essence_from_article_nine_supplies_the_common_form_for_simultaneous_vision Person Kind essence seen medium likenessIn joined together union exemplars presence oneAct one two instances.1 instances.2
  exact ⟨h,⟨one,two,distinctObjects,h⟩⟩

/-- ST I. 85.4, ad 1 Augustine’s time of a created spirit. -/
theorem a_change_in_the_species_exercised_can_mark_a_succession_without_a_change_of_bodily_place
    (Stage Place Content : Type)
    (first second : Stage)
    (place : Stage → Place)
    (thought : Stage → Content)
    (earlier : Stage → Stage → Prop)
    (orderLaw : earlier first second)
    (stablePlace : place first = place second)
    (difference : thought first ≠ thought second)
    : first ≠ second ∧ ¬ (∀ x y, earlier x y → place x ≠ place y) ∧ (∃ x y, place x = place y ∧ thought x ≠ thought y) := by
  exact ⟨fun e => difference (congrArg thought e),fun all => all _ _ orderLaw stablePlace,⟨first,second,stablePlace,difference⟩⟩

/-- ST I. 85.4, ad 2 Incompatibility without direct opposition. -/
theorem two_figures_may_be_other_than_contraries_and_still_fail_to_determine_the_same_outline_in_the_same_respect
    (Outline : Type)
    (figure : Outline)
    (triangle square : Outline → Prop)
    (sides : Outline → Nat)
    (three : ∀ x, triangle x → sides x = 3)
    (four : ∀ x, square x → sides x = 4)
    : ¬ (triangle figure ∧ square figure) ∧ (∀ x, triangle x → ¬ square x) := by
  have n : ∀ x, triangle x → ¬ square x := by
    intro x t s
    have a := three x t
    have b := four x s
    omega
  exact ⟨fun h => n _ h.1 h.2,n⟩

/-- ST I. 85.4, ad 3 One whole and its parts considered separately. -/
theorem the_whole_may_be_grasped_before_each_constituent_is_considered_under_its_own_description
    (Part : Type)
    (wall roof : Part)
    (inWhole consideredInOwnRight : Part → Prop)
    (combined : inWhole wall ∧ inWhole roof)
    (focus : consideredInOwnRight wall ∧ ¬ consideredInOwnRight roof)
    : (inWhole roof ∧ ¬ consideredInOwnRight roof) ∧ ¬ (∀ x, inWhole x → consideredInOwnRight x) ∧ wall ≠ roof := by
  exact ⟨⟨combined.2,focus.2⟩,fun all => focus.2 (all _ combined.2),fun e => focus.2 (e ▸ focus.1)⟩

/-- ST I. 85.4, ad 4 The act of comparing. -/
theorem the_two_terms_of_a_comparison_can_be_presented_under_its_one_relative_description
    (Line : Type)
    (short long : Line)
    (lengthOf : Line → Nat)
    (inComparison : Line → Prop)
    (relationCase : lengthOf short < lengthOf long)
    (reference : ∀ x y, lengthOf x < lengthOf y → inComparison x ∧ inComparison y)
    : (inComparison short ∧ inComparison long) ∧ short ≠ long := by
  refine ⟨reference _ _ relationCase,?_⟩
  intro e
  rw [e] at relationCase
  omega

end Aquinas.Prima
