import Scholasticism.Aquinas.CountingTheFormOrCountingItsBearers

namespace Aquinas.Prima

/-- ST I. 39.4, arg. 1 The logicians’ premise. -/
theorem classifying_god_as_singular_in_every_semantic_respect_would_fix_its_reference_to_what_it_signifies
    (Kind : Type)
    (word essence : Kind)
    (pluralizable singular : Kind → Prop)
    (signified referred : Kind → Kind)
    (number : ¬ pluralizable word)
    (classify : ∀ t, ¬ pluralizable t → singular t)
    (rule : ∀ t, singular t → referred t = signified t)
    (meaning : signified word = essence)
    : singular word ∧ referred word = essence := ⟨classify _ number,(rule _ (classify _ number)).trans meaning⟩

/-- ST I. 39.4, arg. 2 Reference in the subject position. -/
theorem an_invariant_reference_across_predicates_would_transfer_the_essential_reading_of_creates_to_generates
    (Kind : Type)
    (creation generation essence : Kind)
    (sameTense : Kind → Kind → Prop)
    (referent : Kind → Kind)
    (tense : sameTense creation generation)
    (immobility : ∀ x y, sameTense x y → referent x = referent y)
    (creationScope : referent creation = essence)
    : referent generation = essence := (immobility _ _ tense).symm.trans creationScope

/-- ST I. 39.4, arg. 3 Begetting and nonbegetting. -/
theorem opposite_personal_predications_yield_opposite_witnesses_while_a_second_god_requires_a_further_counting_rule
    (Person Kind : Type)
    (father son : Person)
    (divine begets : Person → Prop)
    (nature : Person → Kind)
    (first : divine father ∧ begets father)
    (second : divine son ∧ ¬ begets son)
    (divineUnity : nature father = nature son)
    : ((∃ p, divine p ∧ begets p) ∧ (∃ p, divine p ∧ ¬ begets p)) ∧ ¬ (∀ p q, begets p → ¬ begets q → nature p ≠ nature q) := ⟨⟨⟨father,first⟩,⟨son,second⟩⟩,fun rule => rule _ _ first.2 second.2 divineUnity⟩

/-- ST I. 39.4, arg. 4 The two proposed objects of generation. -/
theorem the_dilemma_of_self_generation_or_a_second_divinity_leaves_out_a_person_distinct_in_one_nature
    (Person Kind : Type)
    (father son : Person)
    (divine : Person → Prop)
    (begets : Person → Person → Prop)
    (nature : Person → Kind)
    (giver : divine father)
    (receiver : divine son)
    (birth : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (equality : ∀ a c, begets a c → nature a = nature c)
    : ¬ (∀ a c, divine a → divine c → begets a c → a = c ∨ nature a ≠ nature c) := by
  obtain ⟨a,c,da,dc,g,n⟩ := Lombard.god_begetting_god_supplies_no_second_divine_nature father son divine begets nature giver receiver birth noSelf equality
  exact fun all => n (all a c da dc g)

/-- ST I. 39.4, arg. 5 An affirmative and a negative relative clause. -/
theorem denying_the_fatherhood_of_the_begotten_subject_does_not_negate_his_divinity
    (Person : Type)
    (father son : Person)
    (divine paternal : Person → Prop)
    (origin : paternal father ∧ ¬ paternal son)
    (godhead : divine father ∧ divine son)
    : ¬ (divine son ∧ paternal son) ∧ ¬ (¬ (divine son ∧ paternal son) → ¬ divine son) := by
  have no : ¬ (divine son ∧ paternal son) := fun h => origin.2 h.2
  exact ⟨no,fun scopeClaim => scopeClaim no godhead.2⟩

/-- ST I. 39.4, s. c. God from God. -/
theorem god_from_god_in_the_creed_supplies_two_divine_subjects_in_one_generation
    (Person Kind : Type)
    (father son : Person)
    (divine : Person → Prop)
    (begets : Person → Person → Prop)
    (nature : Person → Kind)
    (fatherGod : divine father)
    (sonGod : divine son)
    (birth : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (same : ∀ a b, begets a b → nature a = nature b)
    : ∃ a b, divine a ∧ divine b ∧ begets a b ∧ a ≠ b ∧ nature a = nature b := by
  obtain ⟨a,c,da,dc,g,n⟩ := Lombard.god_begetting_god_supplies_no_second_divine_nature father son divine begets nature fatherGod sonGod birth noSelf same
  exact ⟨a,c,da,dc,g,fun e => n (Or.inl e),same _ _ g⟩

/-- ST I. 39.4, co. Two explanations of concrete divine names. -/
theorem referring_to_a_bearer_is_proper_to_a_concrete_name_even_when_the_perfection_it_signifies_is_undivided
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (canRefer : Person → Prop)
    (other : father ≠ son)
    (single : nature father = nature son)
    (bearers : canRefer father ∧ canRefer son)
    : (∃ p q, canRefer p ∧ canRefer q ∧ p ≠ q) ∧ ¬ (∀ p q, nature p = nature q → p = q) := ⟨⟨father,son,bearers.1,bearers.2,other⟩,Lombard.assigning_the_shared_nature_cannot_distinguish_the_persons father son nature other single⟩

/-- ST I. 39.4, co. One, two and three personal referents. -/
theorem a_single_concrete_name_can_cover_one_begetter_two_spirating_persons_and_three_persons_in_the_doxology
    (Person : Type)
    (father son spirit : Person)
    (gen spir honor : Person → Prop)
    (allGen : ∀ p, gen p ↔ p = father)
    (allSpir : ∀ p, spir p ↔ p = father ∨ p = son)
    (doxology : honor father ∧ honor son ∧ honor spirit)
    (personal : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    : (gen father ∧ ¬ gen son) ∧ (spir son ∧ ¬ spir spirit) ∧ honor spirit ∧ ¬ (∀ p, honor p → spir p) := by
  have n : ¬ spir spirit := fun h => ((allSpir _).mp h).elim personal.2.2.symm personal.2.1.symm
  exact ⟨⟨(allGen _).mpr rfl,fun h => personal.1 ((allGen _).mp h).symm⟩,⟨(allSpir _).mpr (Or.inr rfl),n⟩,doxology.2.2,fun h => n (h _ doxology.2.2)⟩

/-- ST I. 39.4, ad 1 What God shares with singular and common terms. -/
theorem singularity_of_the_form_signified_and_generality_across_its_personal_bearers_can_coexist
    (Person Kind : Type)
    (father son : Person)
    (deity : Kind)
    (nature : Person → Kind)
    (other : father ≠ son)
    (common : nature father = deity ∧ nature son = deity)
    : (∃ p q, p ≠ q ∧ nature p = deity ∧ nature q = deity) ∧ ¬ (∀ x y, nature x = nature y → x = y) := ⟨⟨father,son,other,common⟩,Lombard.assigning_the_shared_nature_cannot_distinguish_the_persons father son nature other (common.1.trans common.2.symm)⟩

/-- ST I. 39.4, ad 2 The limit of the second objection. -/
theorem a_predicate_can_select_among_already_admissible_bearers_without_introducing_a_new_semantic_capacity
    (Person : Type)
    (father son : Person)
    (available chosen : Person → Prop)
    (rangeData : available father ∧ available son)
    (context : chosen father ∧ ¬ chosen son)
    (scope : ∀ p, chosen p → available p)
    : (∃ p, available p ∧ ¬ chosen p) ∧ ¬ (∃ p, chosen p ∧ ¬ available p) := ⟨⟨son,rangeData.2,context.2⟩,fun ⟨_,c,n⟩ => n (scope _ c)⟩

/-- ST I. 39.4, ad 3 The unqualified negative. -/
theorem a_positive_notional_predicate_can_select_the_father_while_a_bare_negation_does_not_select_the_son
    (Person : Type)
    (father son : Person)
    (divine begets born : Person → Prop)
    (paternity : divine father ∧ begets father)
    (filiation : divine son ∧ born son ∧ ¬ begets son)
    : (divine son ∧ born son ∧ ¬ begets son) ∧ ¬ (∀ p, divine p → ¬ begets p) := ⟨filiation,fun none => none _ paternity.1 paternity.2⟩

/-- ST I. 39.4, ad 4 Augustine’s letter to Maximus. -/
theorem augustines_another_self_can_preserve_the_full_divinity_without_making_generation_reflexive
    (Person Kind : Type)
    (father son : Person)
    (begets : Person → Person → Prop)
    (nature : Person → Kind)
    (origin : begets father son)
    (asymmetric : ∀ p q, begets p q → ¬ begets q p)
    (common : nature father = nature son)
    : (father ≠ son ∧ ¬ begets father father) ∧ nature father = nature son := by
  have no : ∀ p, ¬ begets p p := fun p h => asymmetric p p h h
  exact ⟨⟨fun e => no son (e ▸ origin),no father⟩,common⟩

/-- ST I. 39.4, ad 4 An apposition suggested by other writers. -/
theorem another_who_is_god_and_another_god_change_which_predicate_receives_the_difference
    (Person Kind : Type)
    (father son : Person)
    (divine : Person → Prop)
    (nature : Person → Kind)
    (other : son ≠ father)
    (godhead : divine son)
    (one : nature son = nature father)
    : (son ≠ father ∧ divine son) ∧ ¬ (divine son ∧ nature son ≠ nature father) := ⟨⟨other,godhead⟩,fun h => h.2 one⟩

/-- ST I. 39.4, ad 5 The ordinary construction and an artificial one. -/
theorem the_apposition_god_the_father_and_the_inserted_relative_have_different_ranges
    (Person Kind : Type)
    (father son : Person)
    (divine : Person → Prop)
    (nature : Person → Kind)
    (birth : father ≠ son)
    (divinity : divine son)
    (common : nature son = nature father)
    : ¬ (divine son ∧ son = father) ∧ (divine son ∧ nature son = nature father) := ⟨fun h => birth h.2.symm,divinity,common⟩

/-- ST I. 39.4, ad 5 The report of Praepositinus’s solution. -/
theorem double_rejection_of_the_relative_clauses_changes_the_scope_of_the_negative
    (Person : Type)
    (son : Person)
    (divine paternal : Person → Prop)
    (who : divine son ∧ ¬ paternal son)
    : (¬ (divine son ∧ paternal son) ∧ ¬ (¬ divine son ∧ ¬ paternal son)) ∧ ¬ ((¬ divine son ∧ ¬ paternal son) ↔ ¬ (divine son ∧ paternal son)) := by
  have negative : ¬ (divine son ∧ paternal son) := fun h => who.2 h.2
  have broad : ¬ (¬ divine son ∧ ¬ paternal son) := fun h => h.1 who.1
  exact ⟨⟨negative,broad⟩,fun e => broad (e.mpr negative)⟩

end Aquinas.Prima
