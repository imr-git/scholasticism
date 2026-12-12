import Scholasticism.Aquinas.PersuasionAtOneInstantAndResponsibilityForConsent

namespace Aquinas.Prima

/-- ST I. 63.9, arg. 1 Counting ways and counting agents. -/
theorem more_ways_of_missing_a_target_do_not_alone_imply_more_actual_misses_than_hits
    (mistakeKinds rightKinds actualFaults actualGood : Nat)
    (possibilities : mistakeKinds = 2 ∧ rightKinds = 1)
    (outcomes : actualFaults = 1 ∧ actualGood = 3)
    : rightKinds < mistakeKinds ∧ actualFaults < actualGood ∧ ¬ (rightKinds < mistakeKinds → actualGood < actualFaults) := by
  omega

/-- ST I. 63.9, arg. 2 Fools without number. -/
theorem neither_an_arbitrarily_large_number_of_fools_nor_a_shared_definition_of_fault_decides_the_comparative_number_of_fallen_angels
    (bound : Nat)
    : ∃ fools wise angelFallen angelFaithful : Nat, bound < fools ∧ fools < wise ∧ angelFallen < angelFaithful := by
  exact ⟨bound + 1,bound + 2,1,2,by omega,by omega,by decide⟩

/-- ST I. 63.9, arg. 3 Individuals and orders. -/
theorem a_majority_of_faithful_individuals_can_coexist_with_a_fallen_member_in_every_order
    (faithfulPerOrder fallenPerOrder orders : Nat)
    (population : faithfulPerOrder = 2 ∧ fallenPerOrder = 1)
    (groups : orders = 9)
    : (0 < fallenPerOrder ∧ orders * fallenPerOrder < orders * faithfulPerOrder) ∧ orders * fallenPerOrder = 9 := by
  simp [population.1,population.2,groups]

/-- ST I. 63.9, s. c. The helpers surrounding Elisha. -/
theorem elishas_assurance_gives_a_numerical_comparison_of_angelic_parties_only_under_the_interpretation_that_identifies_both_sides
    (withProphet withEnemy faithful fallen : Nat)
    (testimony : withEnemy < withProphet)
    (interpretation : faithful = withProphet ∧ fallen = withEnemy)
    : fallen < faithful ∧ ¬ faithful ≤ fallen := by
  omega

/-- ST I. 63.9, co. When a natural tendency supports a majority. -/
theorem the_majority_conclusion_requires_a_frequency_premise_for_the_ordinary_angelic_inclination_as_well_as_the_classification_of_sin_as_contrary_to_it
    (Kind : Type)
    (ordinary exceptional : Kind)
    (frequency : Kind → Nat)
    (faithful fallen : Nat)
    (classes : frequency ordinary = faithful ∧ frequency exceptional = fallen)
    (normality : frequency exceptional < frequency ordinary)
    : fallen < faithful ∧ ¬ (faithful ≤ fallen) := by
  have lt := rarity_of_what_is_contrary_to_inclination Kind faithful fallen ordinary exceptional frequency classes.1 classes.2 normality
  exact ⟨lt,Nat.not_le_of_lt lt⟩

/-- ST I. 63.9, ad 1 The scope of Aristotle’s example. -/
theorem the_sensory_route_by_which_many_humans_abandon_rational_good_supplies_no_corresponding_frequency_rule_for_purely_intellectual_angels
    (Person : Type)
    (human angel : Person)
    (senses followsSensory : Person → Prop)
    (humanCase : followsSensory human)
    (route : ∀ p, followsSensory p → senses p)
    (angelic : ¬ senses angel)
    : (senses human ∧ ¬ followsSensory angel) ∧ human ≠ angel := by
  have h := route _ humanCase
  exact ⟨⟨h,fun f => angelic (route _ f)⟩,fun e => angelic (e ▸ h)⟩

/-- ST I. 63.9, ad 3 Which order supplied the first rebel?. -/
theorem fall_from_every_order_and_fall_from_the_lowest_order_alone_are_distinct_hypotheses_even_with_the_same_number_of_fallen_persons
    (lowerOnly higherFromLowest higherFromOthers total : Nat)
    (first : lowerOnly = total)
    (distributed : higherFromLowest + higherFromOthers = total)
    (coverage : 0 < higherFromOthers)
    : higherFromLowest < lowerOnly ∧ higherFromLowest + higherFromOthers = lowerOnly := by
  omega

/-- ST I. 63.9, ad 3 Names, qualities and prior membership. -/
theorem scriptures_use_of_titles_from_knowledge_and_power_does_not_establish_that_no_fallen_angel_ever_belonged_to_an_order_named_for_charity_or_indwelling
    (Person : Type)
    (rebel : Person)
    (knowledge sin charity cherubic seraphic indwelling throne : Person → Prop)
    (caseRebel : knowledge rebel ∧ sin rebel)
    (nameK : ∀ p, knowledge p → cherubic p)
    (nameS : ∀ p, seraphic p → charity p)
    (love : ∀ p, charity p → ¬ sin p)
    (nameT : ∀ p, throne p → indwelling p)
    (residence : ∀ p, indwelling p → ¬ sin p)
    : (cherubic rebel ∧ ¬ seraphic rebel) ∧ ¬ throne rebel := by
  have h := knowledge_can_remain_in_the_rebel_while_the_charity_signified_by_seraph_cannot_coexist_with_mortal_sin Person rebel knowledge sin charity cherubic seraphic caseRebel nameK nameS love
  exact ⟨h.1,fun t => residence _ (nameT _ t) caseRebel.2⟩

end Aquinas.Prima
