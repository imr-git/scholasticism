import Scholasticism.Aquinas.TheScopeOfOnlyInAnEssentialPredication

namespace Aquinas.Prima

/-- ST I. 31.4, arg. 1 The addressee of John 17:3. -/
theorem johns_address_to_the_father_would_exclude_the_sons_deity_if_only_marked_personal_identity
    (Kind : Type)
    (father son : Kind)
    (trueGod : Kind → Prop)
    (address : trueGod father)
    (restrictive : ∀ p, trueGod p → p = father)
    (persons : son ≠ father)
    : trueGod father ∧ ¬ trueGod son := ⟨address,fun d => persons (restrictive _ d)⟩

/-- ST I. 31.4, arg. 2 Matthew’s exceptive clause. -/
theorem a_subject_exclusion_in_matthew_would_make_the_father_the_only_knower_even_for_a_common_act
    (Kind : Type)
    (father spirit : Kind)
    (knowsSon : Kind → Prop)
    (exception : ∀ p, knowsSon p → p = father)
    (other : spirit ≠ father)
    : ¬ knowsSon spirit ∧ ¬ (knowsSon father ∧ knowsSon spirit) := by
  have n : ¬ knowsSon spirit := fun e => other (exception _ e)
  exact ⟨n,fun h => n h.2⟩

/-- ST I. 31.4, arg. 3 Socrates and his hand. -/
theorem the_analogy_with_a_part_and_its_subject_requires_all_conceptual_correlates_to_escape_exclusion
    (Kind : Type)
    (father son hand socrates : Kind)
    (included exempt : Kind → Kind → Prop)
    (handCase : included hand socrates)
    (relation : included son father)
    (transfer : ∀ p q, included p q → exempt p q)
    : exempt hand socrates ∧ exempt son father := ⟨transfer _ _ handCase,transfer _ _ relation⟩

/-- ST I. 31.4, arg. 4 The abbreviated hymn. -/
theorem stopping_the_gloria_at_christ_alone_most_high_would_exclude_the_spirit_on_the_personal_reading
    (Kind : Type)
    (jesus spirit : Kind)
    (highest : Kind → Prop)
    (address : highest jesus)
    (absoluteExclusion : ∀ p, highest p → p = jesus)
    (distinction : spirit ≠ jesus)
    : highest jesus ∧ ¬ highest spirit := ⟨address,fun t => distinction (absoluteExclusion _ t)⟩

/-- ST I. 31.4, s. c. Two expository propositions. -/
theorem the_positive_half_of_the_father_alone_is_god_can_hold_while_the_exclusion_fails
    (Kind : Type)
    (father son : Kind)
    (divine : Kind → Prop)
    (confession : divine father ∧ divine son)
    (persons : son ≠ father)
    : divine father ∧ ¬ (divine father ∧ (∀ p, divine p → p = father)) := by
  have h := father_alone_excludes_the_divine_son Kind son father divine confession.2 persons
  exact ⟨confession.1,fun both => h both.2⟩

/-- ST I. 31.4, co. Subject, companionship, and paternity. -/
theorem the_only_father_can_be_divine_in_the_company_of_another_divine_person
    (Kind : Type)
    (father son : Kind)
    (paternal divine : Kind → Prop)
    (withSubject : Kind → Kind → Prop)
    (fatherData : paternal father ∧ divine father)
    (property : ∀ p, paternal p → p = father)
    (persons : son ≠ father)
    (sonData : divine son ∧ withSubject son father)
    : (divine father ∧ ¬ (∃ p, paternal p ∧ p ≠ father)) ∧ (∃ p, withSubject p father ∧ p ≠ father) ∧ ¬ (∀ p, divine p → p = father) := by
  have h := Lombard.one_father_excludes_an_additional_bearer_of_paternity father paternal fatherData.1 property
  have d := Lombard.alone_restricts_paternity_differently_from_divinity father son paternal divine property persons sonData.1
  exact ⟨⟨fatherData.2,h.2⟩,⟨son,sonData.2,persons⟩,d.2⟩

/-- ST I. 31.4, co. Another who and another what. -/
theorem exclusion_by_nature_and_exclusion_by_personal_identity_have_opposite_verdicts_for_the_same_predicate
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (divine : Person → Prop)
    (shared : ∀ p, divine p → nature p = nature father)
    (sonData : divine son ∧ son ≠ father)
    : (∀ p, nature p ≠ nature father → ¬ divine p) ∧ ¬ (∀ p, divine p → p = father) := ⟨fun p other d => other (shared p d),father_alone_excludes_the_divine_son Person son father divine sonData.1 sonData.2⟩

/-- ST I. 31.4, ad 1 Augustine’s order of John’s words. -/
theorem under_advocated_reading_of_john_the_unnamed_spirit_can_be_included_in_the_single_divine_referent
    (Kind : Type)
    (father son spirit : Kind)
    (named understood : Kind → Prop)
    (bond : Kind → Kind → Kind → Prop)
    (first : named father)
    (second : named son)
    (silence : ¬ named spirit)
    (peace : bond spirit father son)
    (reading : ∀ p x y, named x → named y → bond p x y → understood p)
    : (∃ p, understood p ∧ ¬ named p) ∧ ¬ (∀ p, understood p → named p) := by
  have h := Lombard.an_unmentioned_person_can_be_understood_in_the_unity_named_by_john father son spirit named understood bond first second silence peace reading
  exact ⟨⟨spirit,h.1,silence⟩,h.2⟩

/-- ST I. 31.4, ad 1 Aquinas’s second reading of the prayer. -/
theorem the_alternative_johannine_reading_can_keep_the_personal_addressee_and_exclude_only_another_nature
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (divine : Person → Prop)
    (shared : ∀ p, divine p → nature p = nature father)
    (sonData : divine son ∧ son ≠ father)
    : nature son = nature father ∧ (∀ p, nature p ≠ nature father → ¬ divine p) ∧ ¬ (∀ p, divine p → p = father) := by
  have h := exclusion_by_nature_and_exclusion_by_personal_identity_have_opposite_verdicts_for_the_same_predicate Person Kind father son nature divine shared sonData
  exact ⟨shared _ sonData.1,h⟩

/-- ST I. 31.4, ad 2 The range of no one. -/
theorem matthews_exception_requires_a_range_wide_enough_to_include_the_father_whom_it_names
    (Person Kind : Type)
    (father son spirit : Person)
    (human rational : Person → Prop)
    (nature : Person → Kind)
    (knowsSon : Kind → Prop)
    (rangeOfFather : rational father ∧ ¬ human father)
    (knowledge : knowsSon (nature father))
    (common : nature son = nature father ∧ nature spirit = nature father)
    : (∃ p, rational p ∧ ¬ human p) ∧ (knowsSon (nature son) ∧ knowsSon (nature spirit)) ∧ ¬ (∀ p, rational p → human p) := ⟨⟨father,rangeOfFather⟩,⟨common.1 ▸ knowledge,common.2 ▸ knowledge⟩,fun h => rangeOfFather.2 (h _ rangeOfFather.1)⟩

/-- ST I. 31.4, ad 3 What the example of a hand presupposes. -/
theorem a_correlative_included_in_a_name_can_still_denote_a_distinct_subject_outside_the_exception_for_parts
    (Kind : Type)
    (father son : Kind)
    (impliesCorrelative exempt : Kind → Kind → Prop)
    (reference : impliesCorrelative father son)
    (persons : father ≠ son)
    (exceptionRule : ∀ p q, exempt p q → p = q)
    : ¬ exempt father son ∧ ¬ (∀ p q, impliesCorrelative p q → exempt p q) := by
  have n : ¬ exempt father son := fun e => persons (exceptionRule _ _ e)
  exact ⟨n,fun h => n (h _ _ reference)⟩

/-- ST I. 31.4, ad 4 The full liturgical sentence. -/
theorem the_continuation_of_the_gloria_joins_the_spirit_to_the_son_in_the_fathers_glory
    (Kind : Type)
    (christ spirit father : Kind)
    (highest : Kind → Prop)
    (joinedInGlory : Kind → Kind → Kind → Prop)
    (address : highest christ)
    (continuation : joinedInGlory christ spirit father)
    (liturgy : ∀ p q r, highest p → joinedInGlory p q r → highest q)
    (distinction : spirit ≠ christ)
    : (highest christ ∧ highest spirit) ∧ ¬ (∀ p, highest p → p = christ) := by
  have h := liturgy _ _ _ address continuation
  exact ⟨⟨address,h⟩,fun e => distinction (e _ h)⟩

end Aquinas.Prima
