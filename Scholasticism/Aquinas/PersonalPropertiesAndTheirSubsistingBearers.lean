import Scholasticism.Aquinas.FourOrdersForAppropriatingTheCommonPerfections

namespace Aquinas.Prima

/-- ST I. 40.1, arg. 1 The two failures of one-to-one counting. -/
theorem two_relations_in_one_father_and_one_relation_in_two_persons_preclude_a_bijection_of_incidence
    (Person Kind : Type)
    (father son : Person)
    (paternity spiration : Kind)
    (borne : Kind → Person → Prop)
    (relations : paternity ≠ spiration)
    (persons : father ≠ son)
    (paternal : borne paternity father)
    (spirative : borne spiration father ∧ borne spiration son)
    : ¬ (∀ p r s, borne r p → borne s p → r = s) ∧ ¬ (∀ r p q, borne r p → borne r q → p = q) := ⟨fun one => relations (one _ _ _ paternal spirative.1),fun one => persons (one _ _ _ spirative.1 spirative.2)⟩

/-- ST I. 40.1, arg. 2 What can be in itself. -/
theorem aristotles_primary_containment_requires_distinct_terms_but_does_not_exhaust_the_senses_of_in
    (Kind : Type)
    (relation person whole : Kind)
    (contained derivative : Kind → Kind → Prop)
    (resides : contained relation person)
    (primary : ∀ x, ¬ contained x x)
    (jarOfWine : derivative whole whole)
    : relation ≠ person ∧ ¬ (∀ x y, derivative x y → contained x y) := ⟨fun e => primary _ (e ▸ resides),fun transfer => primary _ (transfer _ _ jarOfWine)⟩

/-- ST I. 40.1, arg. 3 The Father generates. -/
theorem the_opposed_licensing_of_generates_distinguishes_the_names_without_by_itself_distinguishing_the_reality
    (Kind Person : Type)
    (father paternity : Kind)
    (denotes : Kind → Person)
    (takesVerb : Kind → Prop)
    (usage : takesVerb father ∧ ¬ takesVerb paternity)
    (proposed : ∀ x y, denotes x = denotes y → takesVerb x → takesVerb y)
    : denotes father ≠ denotes paternity ∧ father ≠ paternity := by
  have diff : denotes father ≠ denotes paternity := fun same => usage.2 (proposed _ _ same usage.1)
  exact ⟨diff,fun e => diff (congrArg denotes e)⟩

/-- ST I. 40.1, s. c. Boethius on what is and that by which it is. -/
theorem a_simple_bearer_and_the_intrinsic_ground_by_which_he_is_father_cannot_count_as_two_reals
    (Person Kind : Type)
    (father son : Person)
    (paternalReality bearerReality : Kind)
    (intrinsic : Prop)
    (hasSon : Person → Person → Prop)
    (presentProperty : intrinsic)
    (simplicity : intrinsic → paternalReality = bearerReality)
    (kinship : hasSon father son)
    (distinct : father ≠ son)
    : paternalReality = bearerReality ∧ father ≠ son ∧ ¬ (∀ p q, hasSon p q → p = q) := by
  have h := Lombard.intrinsic_property_is_real_without_identifying_father_and_son father son paternalReality bearerReality intrinsic hasSon presentProperty simplicity kinship distinct
  exact ⟨h.1,distinct,h.2⟩

/-- ST I. 40.1, co. The proposal that relations stand alongside. -/
theorem a_reference_to_another_can_be_intrinsic_to_the_subsisting_divine_subject
    (Kind : Type)
    (fatherhood propertyReality essenceReality personReality : Kind)
    (external refers subsists : Kind → Prop)
    (personal : subsists fatherhood ∧ refers fatherhood)
    (outside : ∀ x, external x → ¬ subsists x)
    (identityOne : propertyReality = essenceReality)
    (identityTwo : essenceReality = personReality)
    : (refers fatherhood ∧ ¬ external fatherhood) ∧ propertyReality = personReality := by
  have h := a_merely_external_comparison_cannot_supply_the_intrinsic_subsistence_of_a_divine_person Kind fatherhood external refers subsists personal outside
  exact ⟨⟨personal.2,h.1⟩,identityOne.trans identityTwo⟩

/-- ST I. 40.1, co. The proposal of a distinction only in speech. -/
theorem signifying_a_real_intrinsic_property_as_a_form_allows_both_identity_and_being_in_the_person
    (Person Kind : Type)
    (father : Person)
    (paternity : Kind)
    (reality : Person → Kind)
    (signification : Kind → Kind)
    (aForm inSubject : Kind → Person → Prop)
    (merelyVerbal : Kind → Prop)
    (ground : aForm paternity father)
    (incidence : ∀ x p, aForm x p → inSubject x p)
    (real : ∀ x p, aForm x p → ¬ merelyVerbal x)
    (simplicity : ∀ x p, aForm x p → signification x = reality p)
    : (inSubject paternity father ∧ signification paternity = reality father) ∧ ¬ merelyVerbal paternity := ⟨⟨incidence _ _ ground,simplicity _ _ ground⟩,real _ _ ground⟩

/-- ST I. 40.1, ad 1 Two uses of simplicity. -/
theorem the_reality_of_a_personal_property_and_the_shared_reality_of_common_spiration_answer_different_identity_questions
    (Person Kind : Type)
    (father son : Person)
    (paternal spirative : Kind)
    (bears : Kind → Person → Prop)
    (sameReality : Person → Kind)
    (common : Kind)
    (personal : bears paternal father ∧ ¬ bears paternal son)
    (shared : bears spirative father ∧ bears spirative son)
    (ground : sameReality father = common ∧ sameReality son = common)
    : (paternal ≠ spirative ∧ sameReality father = sameReality son) ∧ ¬ (∀ p, bears spirative p → p = father) := by
  have persons : son ≠ father := fun e => personal.2 (e.symm ▸ personal.1)
  exact ⟨⟨fun e => personal.2 (e.symm ▸ shared.2),ground.1.trans ground.2.symm⟩,fun only => persons (only _ shared.2)⟩

/-- ST I. 40.1, ad 2 The forms determine the persons. -/
theorem a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence
    (Person Kind : Type)
    (father son : Person)
    (nature mark : Person → Kind)
    (common : nature father = nature son)
    (opposite : mark father ≠ mark son)
    : (father ≠ son ∧ nature father = nature son) ∧ ¬ (∃ f : Kind → Kind, (∀ p, mark p = f (nature p))) := by
  have h := Lombard.personal_determination_does_not_factor_through_the_common_nature father son nature mark common opposite
  exact ⟨⟨h.1,common⟩,h.2⟩

/-- ST I. 40.1, ad 3 Why paternity generates is rejected. -/
theorem a_property_only_expression_cannot_be_the_grammatical_subject_of_the_notional_act
    (Kind Person : Type)
    (father paternity : Kind)
    (signifies : Kind → Person)
    (bearer accepts : Kind → Prop)
    (same : signifies father = signifies paternity)
    (scope : bearer father ∧ ¬ bearer paternity)
    (rule : ∀ n, accepts n ↔ bearer n)
    : (accepts father ∧ ¬ accepts paternity) ∧ ¬ (∀ n m, signifies n = signifies m → (accepts n ↔ accepts m)) := by
  have h := sameness_of_the_reality_signified_does_not_make_distinct_modes_of_speaking_interchangeable Kind Person father paternity signifies bearer accepts same scope rule
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

end Aquinas.Prima
