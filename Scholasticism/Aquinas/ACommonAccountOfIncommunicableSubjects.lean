import Scholasticism.Aquinas.IndivisionAndThePositiveMeaningOfNumericalTerms

namespace Aquinas.Prima

/-- ST I. 30.4, arg. 1 Common to the three in what respect. -/
theorem restricting_every_shared_name_to_direct_essential_signification_would_exclude_person
    (Kind : Type)
    (personName : Kind)
    (saidOfAll directlyEssential : Kind → Prop)
    (restriction : ∀ n, saidOfAll n → directlyEssential n)
    (relation : ¬ directlyEssential personName)
    : ¬ saidOfAll personName := fun h => relation (restriction _ h)

/-- ST I. 30.4, arg. 2 The proposed conflict with Richard’s definition. -/
theorem richards_incommunicability_would_exclude_a_shared_predicate_only_if_the_predicate_itself_were_shared_personal_existence
    (Person Kind : Type)
    (father son : Person)
    (calledPerson : Person → Prop)
    (personalExistence : Person → Kind)
    (different : father ≠ son)
    (richard : ∀ p q, personalExistence p = personalExistence q → p = q)
    (transfer : ∀ p q, calledPerson p → calledPerson q → personalExistence p = personalExistence q)
    : ¬ (calledPerson father ∧ calledPerson son) := fun h => different (richard _ _ (transfer _ _ h.1 h.2))

/-- ST I. 30.4, arg. 3 The alternatives proposed for commonality. -/
theorem the_dilemma_excludes_common_predication_only_if_every_common_concept_is_a_genus_or_species
    (Kind : Type)
    (personName : Kind)
    (commonPredication oneSharedSubject generic universalKind : Kind → Prop)
    (division : ∀ n, commonPredication n → oneSharedSubject n ∨ generic n)
    (single : ¬ oneSharedSubject personName)
    (classification : ∀ n, generic n → universalKind n)
    (noGenus : ¬ universalKind personName)
    : ¬ commonPredication personName := fun h => (division _ h).elim single (fun g => noGenus (classification _ g))

/-- ST I. 30.4, s. c. The common answer in Augustine. -/
theorem the_common_answer_three_persons_differs_from_a_proper_name_selecting_only_the_father
    (Person : Type)
    (father son spirit : Person)
    (calledPerson : Person → Prop)
    (other : father ≠ son)
    (third : father ≠ spirit)
    (common : calledPerson father ∧ calledPerson son ∧ calledPerson spirit)
    : (calledPerson father ∧ calledPerson son ∧ calledPerson spirit) ∧ ¬ (∀ p, p = father) ∧ ¬ (∀ p, calledPerson p → p = father) := by
  have h := Lombard.a_personal_name_proper_to_one_cannot_answer_what_all_three_are_but_the_common_name_can father son spirit calledPerson other third common
  exact ⟨h.1,h.2.1,fun r => other (r _ h.1.2.1).symm⟩

/-- ST I. 30.4, co. Two insufficient accounts of commonality. -/
theorem a_negative_property_or_a_logical_intention_alone_cannot_supply_a_subsisting_subject
    (Kind : Type)
    (negativeMark logicalMark : Kind)
    (meetsNegative meetsLogical hasBearer : Kind → Prop)
    (negation : meetsNegative negativeMark ∧ ¬ hasBearer negativeMark)
    (intention : meetsLogical logicalMark ∧ ¬ hasBearer logicalMark)
    : ¬ (∀ n, meetsNegative n → hasBearer n) ∧ ¬ (∀ n, meetsLogical n → hasBearer n) := ⟨fun r => negation.2 (r _ negation.1),fun r => intention.2 (r _ intention.1)⟩

/-- ST I. 30.4, co. An unspecified human and Socrates. -/
theorem an_indefinite_singular_can_pick_out_an_individual_without_specifying_which_individual
    (Person : Type)
    (socrates plato : Person)
    (human subsists : Person → Prop)
    (cases : (human socrates ∧ subsists socrates) ∧ (human plato ∧ subsists plato))
    (distinct : socrates ≠ plato)
    : (∃ p, human p ∧ subsists p) ∧ ¬ (∀ p, human p → subsists p → p = socrates) := ⟨⟨socrates,cases.1⟩,fun r => distinct (r _ cases.2.1 cases.2.2).symm⟩

/-- ST I. 30.4, co. The common account of the three. -/
theorem the_same_description_of_subsisting_in_divine_nature_applies_to_each_of_three_persons_without_collapsing_them
    (Person Kind : Type)
    (father son spirit : Person)
    (divineEssence : Kind)
    (nature : Person → Kind)
    (subsists : Person → Prop)
    (oneNature : nature father = divineEssence ∧ nature son = divineEssence ∧ nature spirit = divineEssence)
    (bearers : subsists father ∧ subsists son ∧ subsists spirit)
    (distinction : father ≠ son)
    : (∀ p, p = father ∨ p = son ∨ p = spirit → subsists p ∧ nature p = divineEssence) ∧ ¬ (∀ p q, subsists p → subsists q → nature p = nature q → p = q) := by
  have h := one_account_common_to_distinct_persons Person Kind father son spirit divineEssence nature subsists oneNature bearers
  exact ⟨h,fun f => distinction (f _ _ bearers.1 bearers.2.1 (oneNature.1.trans oneNature.2.1.symm))⟩

/-- ST I. 30.4, ad 1 A common thing and a common account. -/
theorem a_common_description_need_not_designate_one_person_as_its_single_bearer
    (Person : Type)
    (father son : Person)
    (satisfies : Person → Prop)
    (common : satisfies father ∧ satisfies son)
    (distinct : father ≠ son)
    : (∃ p, satisfies p) ∧ ¬ (∃ p, ∀ q, satisfies q → q = p) := by
  refine ⟨⟨father,common.1⟩,?_⟩
  rintro ⟨p,h⟩
  exact distinct ((h _ common.1).trans (h _ common.2).symm)

/-- ST I. 30.4, ad 2 The common mode of incommunicability. -/
theorem an_incommunicable_personal_existence_can_be_proper_to_each_of_two_subjects_under_the_same_rule
    (Person Kind : Type)
    (father son : Person)
    (ownExistence : Person → Kind)
    (unique : ∀ p q, ownExistence p = ownExistence q → p = q)
    (distinct : father ≠ son)
    : ((∀ q, ownExistence father = ownExistence q → father = q) ∧ (∀ q, ownExistence son = ownExistence q → son = q)) ∧ ownExistence father ≠ ownExistence son := ⟨⟨unique father,unique son⟩,fun e => distinct (unique _ _ e)⟩

/-- ST I. 30.4, ad 3 Why common predication here supplies no genus. -/
theorem unity_of_divine_being_excludes_the_generic_instantiation_test_for_this_common_account
    (Person Kind : Type)
    (father son : Person)
    (being : Person → Kind)
    (personal : Person → Prop)
    (genericClass : Prop)
    (persons : personal father ∧ personal son ∧ father ≠ son)
    (unity : being father = being son)
    (separateActs : genericClass → (∀ p q, personal p → personal q → p ≠ q → being p ≠ being q))
    : ¬ genericClass ∧ (∃ p q, personal p ∧ personal q ∧ p ≠ q ∧ being p = being q) := ⟨fun g => separateActs g _ _ persons.1 persons.2.1 persons.2.2 unity,⟨father,son,persons.1,persons.2.1,persons.2.2,unity⟩⟩

end Aquinas.Prima
