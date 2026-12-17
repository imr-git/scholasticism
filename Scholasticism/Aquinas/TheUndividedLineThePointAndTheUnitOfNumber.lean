import Scholasticism.Aquinas.UnderstandingOneConclusionFromProximateAndFirstCauses

namespace Aquinas.Prima

/-- ST I. 85.8, arg. 1 The order implicit in knowing why. -/
theorem a_principle_required_for_a_completed_explanation_need_not_be_the_first_event_of_discovery
    (Stage : Type)
    (initial finished : Stage)
    (recordsEffect knowsCause knowsWhy : Stage → Prop)
    (observation : recordsEffect initial ∧ ¬ knowsCause initial)
    (resolution : knowsWhy finished)
    (dependence : ∀ s, knowsWhy s → knowsCause s)
    : (recordsEffect initial ∧ ¬ knowsWhy initial) ∧ knowsCause finished ∧ initial ≠ finished := by
  have later := dependence _ resolution
  exact ⟨⟨observation.1,fun h => observation.2 (dependence _ h)⟩,later,fun e => observation.2 (e.symm ▸ later)⟩

/-- ST I. 85.8, arg. 2 Points in Euclid and the unit of number. -/
theorem using_points_as_ends_of_a_finite_line_and_units_as_a_measure_gives_two_specific_definitional_dependencies
    (Account Element : Type)
    (segment number divisible : Account)
    (point unit : Element)
    (uses : Account → Element → Prop)
    (boundary : uses segment point)
    (measure : uses number unit)
    (generalCase : ¬ uses divisible point)
    : (uses segment point ∧ uses number unit) ∧ segment ≠ divisible ∧ ¬ (∀ a, uses a point) := by
  exact ⟨⟨boundary,measure⟩,fun e => generalCase (e ▸ boundary),fun all => generalCase (all _)⟩

/-- ST I. 85.8, arg. 3 A likeness between two powers. -/
theorem sharing_simplicity_with_a_power_does_not_suffice_to_be_its_first_known_object
    (Thing : Type)
    (sight hearing colour : Thing)
    (commonPower : Thing → Prop)
    (properTo : Thing → Thing → Prop)
    (powers : commonPower sight ∧ commonPower hearing)
    (sensible : ¬ commonPower colour)
    (access : properTo sight colour ∧ ¬ properTo sight hearing)
    : (properTo sight colour ∧ ¬ properTo sight hearing) ∧ ¬ commonPower colour ∧ ¬ (∀ x p, commonPower x → commonPower p → properTo x p) := by
  exact ⟨access,sensible,fun all => access.2 (all _ _ powers.1 powers.2)⟩

/-- ST I. 85.8, s. c. The privative reading of indivisible. -/
theorem the_indivisible_defined_by_removing_parts_depends_in_knowledge_on_what_part_means
    (Concept : Type)
    (point part : Concept)
    (privative uses prior : Concept → Concept → Prop)
    (definitionCase : privative point part)
    (analysisRule : ∀ x y, privative x y → uses x y)
    (orderLaw : ∀ x y, uses x y → prior y x)
    : prior part point ∧ uses point part := by
  have h := a_privative_definition_presupposes_knowledge_of_its_positive_term Concept point part privative prior uses definitionCase analysisRule orderLaw
  exact ⟨h,analysisRule _ _ definitionCase⟩

/-- ST I. 85.8, co. An undivided continuum. -/
theorem a_line_unbroken_in_act_can_have_two_equal_potential_parts
    (halfLength : Nat)
    (actuallyCut : Prop)
    (positive : 0 < halfLength)
    (current : ¬ actuallyCut)
    : ¬ actuallyCut ∧ (∃ left right, 0 < left ∧ left = right ∧ left + right = halfLength + halfLength ∧ left < halfLength + halfLength) := by
  exact ⟨current,⟨halfLength,halfLength,positive,rfl,rfl,by omega⟩⟩

/-- ST I. 85.8, co. A definition taken as one. -/
theorem grasping_a_species_as_one_object_precedes_articulating_its_parts_as_parts_of_its_definition
    (Stage : Type)
    (early late : Stage)
    (recognizesWhole knowsElements knowsElementsAsParts : Stage → Prop)
    (beginning : recognizesWhole early ∧ knowsElements early ∧ ¬ knowsElementsAsParts early)
    (analysisCase : knowsElementsAsParts late)
    (requirement : ∀ s, knowsElementsAsParts s → recognizesWhole s)
    : (recognizesWhole early ∧ ¬ knowsElementsAsParts early) ∧ recognizesWhole late ∧ ¬ (∀ s, knowsElements s → knowsElementsAsParts s) := by
  exact ⟨⟨beginning.1,beginning.2.2⟩,requirement _ analysisCase,fun all => beginning.2.2 (all _ beginning.2.1)⟩

/-- ST I. 85.8, co. Indivisible in a third sense. -/
theorem the_order_for_a_privatively_conceived_point_cannot_be_transferred_to_a_whole_grasped_before_division
    (Concept : Type)
    (whole analysis part point : Concept)
    (prior : Concept → Concept → Prop)
    (continuum : prior whole analysis)
    (privation : prior part point)
    (asymmetric : ∀ x y, prior x y → ¬ prior y x)
    : (prior whole analysis ∧ ¬ prior analysis whole) ∧ (prior part point ∧ ¬ prior point part) ∧ ¬ (whole = point ∧ analysis = part) := by
  refine ⟨⟨continuum,asymmetric _ _ continuum⟩,⟨privation,asymmetric _ _ privation⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  exact asymmetric _ _ continuum privation

/-- ST I. 85.8, ad 1 Discovery and scientific completion. -/
theorem learning_a_cause_from_an_observed_effect_can_precede_the_return_from_that_cause_to_an_explanation_of_the_effect
    (Object : Type)
    (effect cause : Object)
    (discovery explains : Object → Object → Prop)
    (orderLaw : discovery effect cause)
    (dependence : explains cause effect)
    (asymmetric : ∀ x y, discovery x y → ¬ discovery y x)
    : (discovery effect cause ∧ explains cause effect) ∧ ¬ (∀ x y, explains x y → discovery x y) := by
  exact ⟨⟨orderLaw,dependence⟩,fun all => asymmetric _ _ orderLaw (all _ _ dependence)⟩

/-- ST I. 85.8, ad 2 Euclid’s line and the chosen mark. -/
theorem a_boundary_of_a_segment_and_a_point_marked_on_a_closed_line_have_different_roles
    (Point : Type)
    (startPoint mark : Point)
    (onLoop : Point → Prop)
    (beforeOnLoop beforeOnSegment : Point → Point → Prop)
    (closedCase : onLoop mark)
    (noEnd : ∀ x, onLoop x → (∃ y, beforeOnLoop y x))
    (startCase : ¬ (∃ y, beforeOnSegment y startPoint))
    : (∃ y, beforeOnLoop y mark) ∧ ¬ (∀ x, (∃ y, beforeOnSegment y x)) := by
  exact ⟨noEnd _ closedCase,fun all => startCase (all _)⟩

/-- ST I. 85.8, ad 2 The unit as measure. -/
theorem one_measures_a_number_without_belonging_to_every_account_of_divisibility
    (unitSize : Nat)
    (positive : 0 < unitSize)
    : unitSize + unitSize + unitSize = 3 * unitSize ∧ unitSize < 3 * unitSize := by omega

/-- ST I. 85.8, ad 3 The scope of like is known by like. -/
theorem an_object_is_known_through_its_likeness_in_the_knower_rather_than_merely_through_resembling_the_knowing_power
    (Object : Type)
    (hearing colour : Object)
    (resemblesSight presentedByVisualSpecies : Object → Prop)
    (likeness : resemblesSight hearing ∧ ¬ resemblesSight colour)
    (proper : ¬ presentedByVisualSpecies hearing ∧ presentedByVisualSpecies colour)
    : ¬ (∀ x, resemblesSight x → presentedByVisualSpecies x) ∧ ¬ (∀ x, presentedByVisualSpecies x → resemblesSight x) := by
  exact ⟨fun all => proper.1 (all _ likeness.1),fun all => likeness.2 (all _ proper.2)⟩

end Aquinas.Prima
