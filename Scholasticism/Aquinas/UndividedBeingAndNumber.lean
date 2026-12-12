import Scholasticism.Aquinas.AeviternityAndCommonMeasures

namespace Aquinas.Prima

/-- ST I. 11.1, arg. 1 The unit that begins number. -/
theorem placing_every_sense_of_one_in_quantity_would_contract_its_range_to_a_single_category
    (Kind : Type)
    (spirit : Kind)
    (existsHere quantitative one : Kind → Prop)
    (outside : existsHere spirit ∧ ¬ quantitative spirit)
    (category : ∀ k, one k → quantitative k)
    : ∃ k, existsHere k ∧ ¬ one k := ⟨spirit,outside.1,fun h => outside.2 (category _ h)⟩

/-- ST I. 11.1, arg. 2 One and many as divisions of being. -/
theorem a_division_into_exclusive_and_nonempty_species_would_leave_some_being_outside_unity
    (Kind : Type)
    (collection : Kind)
    (existing one many : Kind → Prop)
    (world : existing collection ∧ many collection)
    (disjoint : ∀ k, many k → ¬ one k)
    : ¬ (∀ k, existing k → one k) := fun all => disjoint _ world.2 (all _ world.1)

/-- ST I. 11.1, arg. 3 Is one being an idle repetition?. -/
theorem the_redundancy_objection_equates_coextension_with_identity_of_signification
    (Kind : Type)
    (being one : Kind)
    (meaning : Kind → Nat)
    (sameRange : Kind → Kind → Prop)
    (extent : sameRange being one)
    (assumption : ∀ x y, sameRange x y → meaning x = meaning y)
    : meaning being = meaning one := assumption _ _ extent

/-- ST I. 11.1, s. c. Dionysius on participation in the one. -/
theorem dionysiuss_universal_participation_in_unity_precludes_any_contracting_difference
    (Kind : Type)
    (existing one : Kind → Prop)
    (contracts : Prop)
    (dionysius : ∀ k, existing k → one k)
    (narrower : contracts → (∃ k, existing k ∧ ¬ one k))
    : ¬ contracts := by intro h; obtain ⟨k,e,absent⟩ := narrower h; exact absent (dionysius _ e)

/-- ST I. 11.1, co. What preserves a composite. -/
theorem dissolution_of_the_unity_of_a_composite_ends_the_being_of_the_whole_in_that_form
    (Kind : Type)
    (before after : Kind)
    (united existsAsWhole : Kind → Prop)
    (constitution : ∀ t, existsAsWhole t ↔ united t)
    (initial : united before)
    (dissolution : ¬ united after)
    : existsAsWhole before ∧ ¬ existsAsWhole after := ⟨(constitution _).2 initial,fun h => dissolution ((constitution _).1 h)⟩

/-- ST I. 11.1, ad 1 The opposed inferences of the historical schools. -/
theorem a_beginning_of_number_and_a_transcendental_condition_need_not_have_the_same_extension
    (Kind : Type)
    (immaterial : Kind)
    (one numerical quantitative : Kind → Prop)
    (subject : one immaterial ∧ ¬ quantitative immaterial)
    (number : ∀ k, numerical k → quantitative k)
    : ¬ (∀ k, one k ↔ numerical k) := fun all => subject.2 (number _ ((all _).1 subject.1))

/-- ST I. 11.1, ad 1 The regress of added unities. -/
theorem a_unifier_requiring_a_strictly_lower_unifier_at_every_step_conflicts_with_a_least_explanatory_rank
    (Kind : Type)
    (least : Kind)
    (rank : Kind → Nat)
    (unifies : Kind → Kind → Prop)
    (minimal : ∀ k, rank least ≤ rank k)
    (added : ∀ k, ∃ u, unifies u k ∧ rank u < rank k)
    : False := by obtain ⟨u,_,lt⟩ := added least; exact (Nat.not_lt_of_ge (minimal u)) lt

/-- ST I. 11.1, ad 2 The several respects in Dionysius’s account. -/
theorem a_difference_in_number_can_coexist_with_one_species_or_one_source
    (Kind : Type)
    (one two : Kind)
    (species : Kind → Nat)
    (plurality : one ≠ two)
    (nature : species one = species two)
    : ¬ (∀ x y, species x = species y → x = y) := fun all => plurality (all _ _ nature)

/-- ST I. 11.1, ad 3 A difference of concept with the same subjects. -/
theorem adding_the_condition_of_indivision_can_change_a_description_without_adding_another_thing
    (Kind : Type)
    (existsHere undivided : Kind → Prop)
    (unity : ∀ k, existsHere k → undivided k)
    : ∀ k, (existsHere k ∧ undivided k) ↔ existsHere k := fun k => ⟨And.left,fun h => ⟨h,unity _ h⟩⟩

/-- ST I. 11.2, arg. 1 Predication of one opposite of the other. -/
theorem a_multitude_that_is_one_in_some_respect_blocks_unqualified_exclusion
    (Kind : Type)
    (collection : Kind)
    (one many : Kind → Prop)
    (collectionCase : one collection ∧ many collection)
    : ¬ (∀ k, many k → ¬ one k) := fun all => all _ collectionCase.2 collectionCase.1

/-- ST I. 11.2, arg. 2 Units that compose a multitude. -/
theorem if_a_whole_could_never_contain_an_opposite_the_units_would_count_against_opposition
    (Kind : Type)
    (unit multitude : Kind)
    (component opposed : Kind → Kind → Prop)
    (constitution : component unit multitude)
    (restriction : ∀ x y, opposed x y → ¬ component x y)
    : ¬ opposed unit multitude := fun h => restriction _ _ h constitution

/-- ST I. 11.2, arg. 3 Few and many. -/
theorem few_and_one_cannot_both_be_the_opposite_of_many_when_opposition_is_treated_as_single_valued
    (Kind : Type)
    (one few many : Kind)
    (opposite : Kind → Kind → Prop)
    (quantitative : opposite many few)
    (unique : ∀ x y, opposite many x → opposite many y → x = y)
    (different : one ≠ few)
    : ¬ opposite many one := fun h => different (unique _ _ h quantitative)

/-- ST I. 11.2, arg. 4 The apparent circle of one and many. -/
theorem a_cycle_of_definitions_cannot_respect_strict_priority
    (unity multitude : Nat)
    (first : unity < multitude)
    (second : multitude < unity)
    : False := by omega

/-- ST I. 11.2, s. c. The accounts defining the opposites. -/
theorem one_and_many_are_incompatible_when_indivision_and_division_are_attributed_in_the_same_respect
    (Kind : Type)
    (one many divided : Kind → Prop)
    (unity : ∀ k, one k → ¬ divided k)
    (plurality : ∀ k, many k → divided k)
    : ∀ k, ¬ (one k ∧ many k) := fun k ⟨o,m⟩ => unity k o (plurality k m)

/-- ST I. 11.2, co. The two senses of opposition. -/
theorem numerical_measurement_and_privative_opposition_are_two_different_relations
    (Kind : Type)
    (unit many : Kind)
    (divided : Kind → Prop)
    (measures countedWith : Kind → Kind → Prop)
    (indivision : ¬ divided unit)
    (plurality : divided many)
    (count : countedWith many unit)
    (definition : ∀ x u, countedWith x u → measures u x)
    : measures unit many ∧ unit ≠ many := by have h := unity_opposed_to_division Kind unit many divided measures countedWith indivision plurality count definition; exact ⟨h.2,h.1⟩

/-- ST I. 11.2, ad 1 Privation has a subject. -/
theorem a_privation_in_an_existing_subject_removes_a_particular_form_without_annihilating_its_subject
    (Kind : Type)
    (subject : Kind)
    (existsHere sees : Kind → Prop)
    (privation : existsHere subject ∧ ¬ sees subject)
    : ¬ (∀ k, ¬ sees k → ¬ existsHere k) := fun all => all _ privation.2 privation.1

/-- ST I. 11.2, ad 2 Water and a house. -/
theorem a_part_of_a_heterogeneous_whole_need_not_have_the_form_of_the_whole
    (Kind : Type)
    (beam house : Kind)
    (part : Kind → Kind → Prop)
    (isHouse body : Kind → Prop)
    (component : part beam house ∧ body beam)
    (building : isHouse house)
    (piece : ¬ isHouse beam)
    : (∃ k, part k house ∧ body k) ∧ ¬ (∀ k, part k house → isHouse k) := ⟨⟨beam,component⟩,fun all => piece (all _ component.1)⟩

/-- ST I. 11.2, ad 3 Two and the double sense of many. -/
theorem two_is_many_absolutely_while_remaining_few_on_a_relative_scale
    (threshold : Nat)
    (large : 2 < threshold)
    : 1 < (2 : Nat) ∧ ¬ threshold ≤ 2 := ⟨by decide,Nat.not_le_of_gt large⟩

/-- ST I. 11.2, ad 4 An order of concepts without a circle. -/
theorem division_can_precede_unity_while_the_apprehension_of_a_multitude_follows_unity
    (being division unity collection : Nat)
    (one : being < division)
    (two : division < unity)
    (three : unity < collection)
    : being < unity ∧ division < collection ∧ division ≠ collection := by omega

end Aquinas.Prima
