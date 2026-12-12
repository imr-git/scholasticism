import Scholasticism.Aquinas.TheFootWideSunTheTasteOfGallAndAFaultInDefinition

namespace Aquinas.Prima

/-- ST I. 85.7, arg. 1 What Augustine’s argument concludes. -/
theorem augustines_exclusion_of_an_understanding_which_falsifies_its_object_leaves_a_question_about_the_range_of_understood_truths
    (Mind Feature : Type)
    (one two : Mind)
    (surface cause : Feature)
    (trueOf : Feature → Prop)
    (knows : Mind → Feature → Prop)
    (accuracy : ∀ p f, knows p f → trueOf f)
    (common : knows one surface ∧ knows two surface)
    (depth : knows two cause ∧ ¬ knows one cause)
    : (trueOf surface ∧ trueOf cause) ∧ one ≠ two ∧ ¬ (∀ f, knows one f ↔ knows two f) := by
  exact ⟨⟨accuracy _ _ common.1,accuracy _ _ depth.1⟩,fun e => depth.2 (e.symm ▸ depth.1),fun all => depth.2 ((all _).2 depth.1)⟩

/-- ST I. 85.7, arg. 2 The equality constitutive of truth. -/
theorem two_reports_can_both_equal_the_observed_value_while_differing_in_their_explanatory_resources
    (Mind : Type)
    (one two : Mind)
    (report depth : Mind → Nat)
    (observedValue : Nat)
    (firstCase : report one = observedValue)
    (secondCase : report two = observedValue)
    (reasons : depth one < depth two)
    : (report one = report two ∧ depth one < depth two) ∧ one ≠ two := by
  refine ⟨⟨firstCase.trans secondCase.symm,reasons⟩,?_⟩
  intro e
  rw [e] at reasons
  omega

/-- ST I. 85.7, arg. 3 The extent of a formal difference. -/
theorem difference_in_intellectual_performance_does_not_by_itself_imply_a_difference_of_species
    (Person Kind : Type)
    (first second : Person)
    (species : Person → Kind)
    (skill : Person → Nat)
    (shared : species first = species second)
    (achievement : skill first < skill second)
    : first ≠ second ∧ ¬ (∀ x y, skill x < skill y → species x ≠ species y) := by
  refine ⟨?_,fun all => all _ _ achievement shared⟩
  intro e
  rw [e] at achievement
  omega

/-- ST I. 85.7, s. c. Two demonstrations of one conclusion. -/
theorem tracing_the_same_conclusion_through_a_proximate_cause_to_a_first_principle_gives_a_stricter_explanatory_reach
    (Person Cause : Type)
    (novice expert : Person)
    (conclusion proximate first : Cause)
    (explains : Person → Cause → Cause → Prop)
    (proximateCase : explains novice conclusion proximate ∧ explains expert conclusion proximate)
    (further : explains expert proximate first)
    (transitive : ∀ p x y z, explains p x y → explains p y z → explains p x z)
    (limitCase : ¬ explains novice conclusion first)
    : (explains expert conclusion first ∧ ¬ explains novice conclusion first) ∧ novice ≠ expert ∧ ¬ (∀ p, explains p conclusion proximate → explains p conclusion first) := by
  have h := transitive _ _ _ _ proximateCase.2 further
  exact ⟨⟨h,limitCase⟩,fun e => limitCase (e.symm ▸ h),fun all => limitCase (all _ proximateCase.1)⟩

/-- ST I. 85.7, co. Two senses of better. -/
theorem holding_the_intelligible_object_fixed_is_compatible_with_degrees_on_the_side_of_the_knower
    (Act Content : Type)
    (first second : Act)
    (objectOf : Act → Content)
    (depth : Act → Nat)
    (subject : Content)
    (one : objectOf first = subject)
    (two : objectOf second = subject)
    (greater : depth first < depth second)
    : (objectOf first = objectOf second ∧ first ≠ second) ∧ (depth first < depth second) := by
  have inequality : depth first ≠ depth second := by omega
  have h := one_truth_can_be_understood_with_different_degrees_of_clarity Act Content Nat first second objectOf depth subject one two inequality
  exact ⟨h,greater⟩

/-- ST I. 85.7, co. The two proposed sources of difference. -/
theorem unequal_availability_of_an_image_or_a_memory_can_affect_an_operation_even_with_a_common_intellectual_capacity
    (Person : Type)
    (one two : Person)
    (capacity : Person → Nat)
    (retrieves reasonsNow : Person → Prop)
    (common : capacity one = capacity two)
    (examples : retrieves one ∧ ¬ retrieves two)
    (sufficesHere : retrieves one → reasonsNow one)
    (necessary : ∀ p, reasonsNow p → retrieves p)
    : (reasonsNow one ∧ ¬ reasonsNow two) ∧ ¬ (∀ x y, capacity x = capacity y → (reasonsNow x ↔ reasonsNow y)) := by
  have a := sufficesHere examples.1
  have n := fun h => examples.2 (necessary _ h)
  exact ⟨⟨a,n⟩,fun all => n ((all _ _ common).1 a)⟩

/-- ST I. 85.7, ad 2 Truth measured against one object. -/
theorem both_judgments_can_be_true_under_one_measure_without_making_the_two_intellectual_acts_equally_perfect
    (Mind : Type)
    (one two : Mind)
    (report depth : Mind → Nat)
    (observedValue : Nat)
    (firstCase : report one = observedValue)
    (secondCase : report two = observedValue)
    (reasons : depth one < depth two)
    : report one = report two ∧ ¬ (∀ p q, report p = report q → depth p = depth q) := by
  have h := two_reports_can_both_equal_the_observed_value_while_differing_in_their_explanatory_resources Mind one two report depth observedValue firstCase secondCase reasons
  refine ⟨h.1.1,?_⟩
  intro all
  have same := all _ _ h.1.1
  omega

/-- ST I. 85.7, ad 3 Numerical and specific difference. -/
theorem individually_diverse_forms_can_belong_to_one_species_when_individuation_follows_their_distinct_recipients
    (Person Form Species : Type)
    (one two : Person)
    (individualForm : Person → Form)
    (kind : Form → Species)
    (different : individualForm one ≠ individualForm two)
    (common : kind (individualForm one) = kind (individualForm two))
    : (∃ f g, f ≠ g ∧ kind f = kind g) ∧ one ≠ two ∧ ¬ (∀ f g, kind f = kind g → f = g) := by
  exact ⟨⟨individualForm one,individualForm two,different,common⟩,fun e => different (congrArg individualForm e),fun all => different (all _ _ common)⟩

end Aquinas.Prima
