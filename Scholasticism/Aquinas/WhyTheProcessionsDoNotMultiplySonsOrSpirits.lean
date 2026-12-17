import Scholasticism.Aquinas.TheAgentThePowerAndTheNatureCommunicated

namespace Aquinas.Prima

/-- ST I. 41.6, arg. 1 A power and its purported exercise. -/
theorem the_objectors_active_construal_of_the_sons_power_would_require_a_second_possible_son
    (Person : Type)
    (son : Person)
    (canBeget : Person → Person → Prop)
    (possibleSon : Person → Prop)
    (power : ∃ p, canBeget son p)
    (offspring : ∀ x y, canBeget x y → possibleSon y)
    (noSelf : ∀ x, ¬ canBeget x x)
    : ∃ p, possibleSon p ∧ p ≠ son := by
  obtain ⟨p,h⟩ := power
  exact ⟨p,offspring _ _ h,fun e => noSelf son (e ▸ h)⟩

/-- ST I. 41.6, arg. 2 What Augustine’s words would imply on one reading. -/
theorem a_literal_possibility_reading_of_augustines_distinction_between_could_and_ought_conflicts_with_the_fixed_origins_of_all_three_persons
    (Person : Type)
    (father son spirit : Person)
    (mightBeget : Person → Person → Prop)
    (couldBeSon isSon mutable : Person → Prop)
    (fitting : Prop)
    (scope : ∀ p, mightBeget son p → p = father ∨ p = son ∨ p = spirit)
    (unbegottenFather : ∀ p, ¬ mightBeget p father)
    (noSelf : ∀ p, ¬ mightBeget p p)
    (generation : ∀ p q, mightBeget p q → couldBeSon q)
    (distinctOrigin : ¬ isSon spirit)
    (changeOfOrigin : ∀ q, ¬ isSon q → couldBeSon q → mutable q)
    (immutable : ¬ mutable spirit)
    : ¬ (∃ p, mightBeget son p) ∧ ¬ ((∃ p, mightBeget son p) ∧ ¬ fitting) := Lombard.the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son father son spirit mightBeget couldBeSon isSon mutable fitting scope unbegottenFather noSelf generation distinctOrigin changeOfOrigin immutable

/-- ST I. 41.6, arg. 3 The unchanged power of the Father. -/
theorem transferring_every_human_fertility_pattern_to_the_greater_power_would_give_the_father_several_distinct_possible_offspring
    (Person : Type)
    (human father first second : Person)
    (canBeget : Person → Person → Prop)
    (greater : Person → Person → Prop)
    (children : canBeget human first ∧ canBeget human second ∧ first ≠ second)
    (stronger : greater father human)
    (transfer : ∀ a b, greater a b → (∃ x y, canBeget b x ∧ canBeget b y ∧ x ≠ y) → (∃ x y, canBeget a x ∧ canBeget a y ∧ x ≠ y))
    : ∃ x y, canBeget father x ∧ canBeget father y ∧ x ≠ y := transfer _ _ stronger ⟨first,second,children⟩

/-- ST I. 41.6, s. c. The three persons and the scope of the modal premise. -/
theorem a_second_possible_son_would_be_an_actual_fourth_person_if_divine_possibility_in_this_case_coincides_with_actuality
    (Person : Type)
    (father son spirit : Person)
    (possibleSon actualSon : Person → Prop)
    (modal : ∀ p, possibleSon p → actualSon p)
    (three : ∀ p, actualSon p → p = father ∨ p = son ∨ p = spirit)
    (excluded : ¬ actualSon father ∧ ¬ actualSon spirit)
    : ∀ p, possibleSon p → p = son := by
  intro p possible
  have born := modal _ possible
  rcases three p born with e | e | e
  · exact False.elim (excluded.1 (e ▸ born))
  · exact e
  · exact False.elim (excluded.2 (e ▸ born))

/-- ST I. 41.6, co. First argument, individuation. -/
theorem the_immateriality_of_a_subsisting_filiation_prevents_two_instances_of_its_one_species
    (Person Kind : Type)
    (son : Person)
    (filiation : Person → Kind)
    (isSon : Person → Prop)
    (materialDifference : Kind → Kind → Prop)
    (witness : isSon son)
    (multiplication : ∀ p q, isSon p → isSon q → filiation p ≠ filiation q → materialDifference (filiation p) (filiation q))
    (immaterial : ∀ p q, ¬ materialDifference (filiation p) (filiation q))
    (subsisting : ∀ p q, isSon p → isSon q → filiation p = filiation q → p = q)
    : (∀ p, isSon p → p = son) ∧ ¬ (∃ p q, isSon p ∧ isSon q ∧ p ≠ q) := by
  classical
  have unique : ∀ p q, isSon p → isSon q → p = q := by
    intro p q h j
    have same : filiation p = filiation q := Classical.byContradiction (fun e => immaterial _ _ (multiplication _ _ h j e))
    exact subsisting _ _ h j same
  exact ⟨fun p h => unique _ _ h witness,fun ⟨p,q,h,j,e⟩ => e (unique _ _ h j)⟩

/-- ST I. 41.6, co. Second argument, the manner of the processions. -/
theorem one_simple_act_of_knowing_and_one_of_loving_yield_one_person_as_word_and_one_as_love
    (Kind Person : Type)
    (actOfKnowing actOfLoving : Kind)
    (asWord asLove : Person → Prop)
    (wordTerm loveTerm : Kind → Person)
    (expression : ∀ p, asWord p → p = wordTerm actOfKnowing)
    (procession : ∀ p, asLove p → p = loveTerm actOfLoving)
    : (∀ p q, asWord p → asWord q → p = q) ∧ (∀ p q, asLove p → asLove q → p = q) := ⟨fun p q h j => (expression p h).trans (expression q j).symm,fun p q h j => (procession p h).trans (procession q j).symm⟩

/-- ST I. 41.6, co. The objects of one intellectual act. -/
theorem the_many_distinct_objects_expressed_do_not_supply_distinct_acts_from_which_additional_words_could_proceed
    (Person Kind : Type)
    (father first second : Person)
    (divineAct : Kind)
    (actFor : Person → Kind)
    (wordFor : Kind → Kind)
    (unity : ∀ p, actFor p = divineAct)
    (things : first ≠ second)
    : wordFor (actFor first) = wordFor (actFor second) ∧ ¬ (∀ p q, wordFor (actFor p) = wordFor (actFor q) → p = q) := by
  have h := one_intellectual_act_can_represent_the_father_and_two_distinct_creatures_in_the_same_concept Person Kind father first second divineAct actFor wordFor unity things
  exact ⟨h.1.2,h.2⟩

/-- ST I. 41.6, co. Third argument, determination to one. -/
theorem a_natural_origin_determinate_to_one_term_excludes_two_terms_under_that_same_mode_of_proceeding
    (Kind Person : Type)
    (birth procession : Kind)
    (natural : Kind → Prop)
    (proceedsBy : Person → Kind → Prop)
    (determinedTerm : Kind → Person)
    (origins : natural birth ∧ natural procession)
    (one : ∀ p a, natural a → proceedsBy p a → p = determinedTerm a)
    : (∀ p q, proceedsBy p birth → proceedsBy q birth → p = q) ∧ (∀ p q, proceedsBy p procession → proceedsBy q procession → p = q) := ⟨fun p q h j => (one p _ origins.1 h).trans (one q _ origins.1 j).symm,fun p q h j => (one p _ origins.2 h).trans (one q _ origins.2 j).symm⟩

/-- ST I. 41.6, co. Fourth argument, the perfection of the person. -/
theorem the_whole_filiation_of_the_perfect_son_leaves_no_unpossessed_constitutive_note_for_another_son
    (Person Kind : Type)
    (perfectSon : Person)
    (son : Person → Prop)
    (filialNote : Kind → Prop)
    (bears : Person → Kind → Prop)
    (full : ∀ n, filialNote n → bears perfectSon n)
    (distinction : ∀ p, son p → p ≠ perfectSon → (∃ n, filialNote n ∧ bears p n ∧ ¬ bears perfectSon n))
    : ¬ (∃ p, son p ∧ p ≠ perfectSon) := by
  rintro ⟨p,h,e⟩
  obtain ⟨n,f,_,missing⟩ := distinction _ h e
  exact missing (full _ f)

/-- ST I. 41.6, ad 1 Three senses of power of begetting. -/
theorem the_active_passive_and_impersonal_readings_of_the_gerund_predicate_different_things_of_the_son
    (Person Kind : Type)
    (father son : Person)
    (naturalPower : Person → Kind)
    (begets : Person → Person → Prop)
    (commonPower : Kind → Prop)
    (birth : begets father son)
    (noActive : ∀ p, ¬ begets son p)
    (shared : naturalPower father = naturalPower son)
    (held : commonPower (naturalPower father))
    : (¬ (∃ p, begets son p) ∧ (∃ p, begets p son)) ∧ commonPower (naturalPower son) := ⟨⟨fun ⟨p,h⟩ => noActive p h,⟨father,birth⟩⟩,shared ▸ held⟩

/-- ST I. 41.6, ad 2 Augustine’s reply to the test of power. -/
theorem making_an_offspring_a_test_of_omnipotence_would_make_every_final_descendant_fail_the_same_test
    (Person : Type)
    (son : Person)
    (omnipotent terminal : Person → Prop)
    (begets later : Person → Person → Prop)
    (full : omnipotent son)
    (stop : terminal son)
    (descent : ∀ p q, begets p q → later q p)
    (last : ∀ p, terminal p → (∀ q, ¬ later q p))
    : omnipotent son ∧ ¬ (∀ p, omnipotent p → (∃ q, begets p q)) := by
  refine ⟨full,?_⟩
  intro testPower
  have h := Lombard.the_test_of_omnipotence_would_exclude_every_terminal_descendant omnipotent terminal begets later testPower descent last
  exact h _ full stop

/-- ST I. 41.6, ad 3 Why counting children does not measure this power. -/
theorem a_single_offspring_can_exhaust_the_immaterial_mode_of_generation_while_the_fathers_power_remains_undiminished
    (Person : Type)
    (father son : Person)
    (possibleSon : Person → Prop)
    (fullPower weak : Person → Prop)
    (power : fullPower father)
    (incompatible : ∀ p, fullPower p → ¬ weak p)
    (single : ∀ q, possibleSon q → q = son)
    : (¬ weak father ∧ ¬ (∃ p q, possibleSon p ∧ possibleSon q ∧ p ≠ q)) ∧ ¬ ((∀ q, possibleSon q → q = son) → weak father) := by
  have no := incompatible _ power
  exact ⟨⟨no,fun ⟨p,q,h,j,e⟩ => e ((single _ h).trans (single _ j).symm)⟩,fun infer => no (infer single)⟩

end Aquinas.Prima
