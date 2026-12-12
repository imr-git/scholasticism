import Scholasticism.Aquinas.AnOrderOfOriginWithoutAnEarlierPerson

namespace Aquinas.Prima

/-- ST I. 42.4, arg. 1 The subject of the sayings in John and Paul. -/
theorem the_inference_from_scriptural_subjection_to_lesser_divine_greatness_requires_a_single_unqualified_respect
    (Person Kind : Type)
    (son father : Person)
    (spoken divine : Kind)
    (lesser subjectTo : Person → Person → Kind → Prop)
    (gospel : lesser son father spoken)
    (paul : subjectTo son father spoken)
    (transfer : ∀ p q r, lesser p q r → lesser p q divine)
    : lesser son father divine ∧ subjectTo son father spoken := ⟨transfer _ _ _ gospel,paul⟩

/-- ST I. 42.4, arg. 2 Does a dignity peculiar to the Father add greatness. -/
theorem personal_paternity_would_make_the_son_inferior_if_possession_of_every_paternal_note_were_required_for_equal_dignity
    (Person Kind : Type)
    (father son : Person)
    (paternity : Kind)
    (dignity : Kind → Prop)
    (possesses : Person → Kind → Prop)
    (equallyGreat : Person → Person → Prop)
    (personal : possesses father paternity ∧ ¬ possesses son paternity)
    (ranked : dignity paternity)
    (transfer : ∀ a b x, equallyGreat a b → dignity x → possesses a x → possesses b x)
    : ¬ equallyGreat father son := fun e => personal.2 (transfer _ _ _ e ranked personal.1)

/-- ST I. 42.4, arg. 3 Three notions and two. -/
theorem different_counts_of_notions_would_imply_different_greatness_under_the_additive_model
    (Person : Type)
    (father son : Person)
    (count greatness : Person → Nat)
    (numbers : count father = 3 ∧ count son = 2)
    (addition : ∀ p q, count p < count q → greatness p < greatness q)
    : greatness son < greatness father ∧ greatness son ≠ greatness father := by
  have c : count son < count father := by rw [numbers.1,numbers.2]; decide
  have g := addition _ _ c
  exact ⟨g,Nat.ne_of_lt g⟩

/-- ST I. 42.4, s. c. The confession in Philippians. -/
theorem pauls_denial_of_usurpation_is_used_as_testimony_to_equality_in_the_form_of_god
    (Person Kind : Type)
    (son father : Person)
    (divine servant : Kind)
    (equal : Person → Person → Kind → Prop)
    (less : Person → Person → Kind → Prop)
    (humbled : Person → Kind → Prop)
    (confession : equal son father divine)
    (exclusion : ∀ a b k, equal a b k → ¬ less a b k)
    (subsequent : humbled son servant)
    : (equal son father divine ∧ ¬ less son father divine) ∧ humbled son servant := ⟨⟨confession,exclusion _ _ _ confession⟩,subsequent⟩

/-- ST I. 42.4, co. No maturation and no defective principle. -/
theorem the_two_created_causes_of_incomplete_filial_perfection_are_absent_in_divine_generation
    (Kind : Type)
    (lessThanFather defectiveSource developing : Kind → Prop)
    (alternatives : ∀ t, lessThanFather t → defectiveSource t ∨ developing t)
    (perfect : ∀ t, ¬ defectiveSource t)
    (immediate : ∀ t, ¬ developing t)
    : (∀ t, ¬ lessThanFather t) ∧ ¬ (∃ t, lessThanFather t) := by
  have no := fun t h => (alternatives t h).elim (perfect t) (immediate t)
  exact ⟨no,fun ⟨t,h⟩ => no t h⟩

/-- ST I. 42.4, co. What Hilary retains in the example. -/
theorem the_adam_and_seth_analogy_transmits_natural_likeness_without_transmitting_the_conditions_of_bodily_birth
    (Person Kind : Type)
    (adam seth father son : Person)
    (nature : Person → Kind)
    (bodily : Person → Prop)
    (bornOf : Person → Person → Prop)
    (births : bornOf seth adam ∧ bornOf son father)
    (likeness : ∀ x y, bornOf x y → nature x = nature y)
    (contrast : bodily seth ∧ ¬ bodily son)
    : (nature seth = nature adam ∧ nature son = nature father) ∧ ¬ (∀ x y, bornOf x y → bodily x) := ⟨⟨likeness _ _ births.1,likeness _ _ births.2⟩,fun general => contrast.2 (general _ _ births.2)⟩

/-- ST I. 42.4, ad 1 Two respects of predication. -/
theorem the_same_person_can_be_lesser_in_the_assumed_nature_and_equal_in_divinity_without_a_contradiction
    (Person Kind : Type)
    (son father : Person)
    (human divine : Kind)
    (lower equal : Person → Person → Kind → Prop)
    (humility : lower son father human)
    (oneDivinity : equal son father divine)
    (opposition : ∀ p q k, equal p q k → ¬ lower p q k)
    : (lower son father human ∧ ¬ lower son father divine) ∧ human ≠ divine := by
  have no := opposition _ _ _ oneDivinity
  exact ⟨⟨humility,no⟩,fun e => no (e ▸ humility)⟩

/-- ST I. 42.4, ad 1 Hilary’s alternative reading. -/
theorem hilarys_authority_of_the_giver_and_the_sons_acknowledgment_of_it_do_not_make_the_received_glory_lesser
    (Person Kind : Type)
    (father son : Person)
    (glory : Person → Kind)
    (givesTo lessInGlory : Person → Person → Prop)
    (origin : givesTo father son)
    (equality : glory son = glory father)
    (inferiority : ∀ p q, lessInGlory p q → glory p ≠ glory q)
    : givesTo father son ∧ ¬ lessInGlory son father ∧ ¬ (∀ p q, givesTo p q → lessInGlory q p) := ⟨origin,Lombard.the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory father son glory givesTo lessInGlory origin equality inferiority⟩

/-- ST I. 42.4, ad 2 What the Father has and who receives from whom. -/
theorem equal_essential_dignity_is_compatible_with_unequal_distribution_of_the_personal_title_paternity
    (Person Kind : Type)
    (father son : Person)
    (receivesFrom : Person → Person → Prop)
    (dignity : Person → Kind)
    (paternal : Person → Prop)
    (origin : receivesFrom son father)
    (underived : ¬ receivesFrom father son)
    (equalDignity : dignity son = dignity father)
    (personal : paternal father ∧ ¬ paternal son)
    : (dignity father = dignity son ∧ ¬ paternal son) ∧ ¬ (∀ a b, receivesFrom a b → dignity a ≠ dignity b) := by
  have h := Lombard.asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin father son receivesFrom dignity origin underived equalDignity
  exact ⟨⟨equalDignity.symm,personal.2⟩,h.2⟩

/-- ST I. 42.4, ad 3 Why the universal-whole analogy fails. -/
theorem the_group_and_each_person_share_the_same_ground_of_greatness_so_adding_persons_does_not_add_divine_greatness
    (Person Kind : Type)
    (single : Person)
    (divineTruth groupTruth : Kind)
    (among : Person → Prop)
    (truthOf : Person → Kind)
    (greatness : Kind → Nat)
    (present : ∃ p, among p)
    (one : ∀ p, truthOf p = divineTruth)
    (common : ∀ p, among p → truthOf p = groupTruth)
    : groupTruth = truthOf single ∧ ¬ (greatness (truthOf single) < greatness groupTruth) := by
  have h := Lombard.the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each single divineTruth groupTruth among truthOf greatness present one common
  exact ⟨h.1,by rw [h.1]; exact Nat.lt_irrefl _⟩

end Aquinas.Prima
