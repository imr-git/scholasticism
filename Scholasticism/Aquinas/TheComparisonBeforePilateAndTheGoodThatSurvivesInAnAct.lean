import Scholasticism.Aquinas.CommonLiabilityAndUnequalDisorders
import Scholasticism.Aquinas.TheDistinctAgentsAndEpistemicConditionsInTheAccounts
import Scholasticism.Aquinas.OppositionPrivationAndTheLimitsOfAFirstEvil

namespace Aquinas.TheComparisonBeforePilateAndTheGoodThatSurvivesInAnAct

/-- I-II.73.2 s.c. The comparison in John 19:11 and the assertion of Pilate’s own fault play distinct roles. -/
theorem a_strict_comparison_allows_a_zero_lower_term_until_pilates_own_liability_is_supplied : (∃ lesser greater : Nat, lesser < greater ∧ lesser = 0) ∧
    (∃ lesser greater : Nat, lesser < greater ∧ 0 < lesser) :=
  ⟨⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩⟩

/-- I-II.73.2 s.c. Compare III.47.6 ad 2 on the distinct recipients of the two immediate acts of handing over. -/
theorem unequal_faults_in_john_do_not_depend_on_identifying_every_handing_over_with_one_act
    {A P : Type} (first second : A) (chief pilate deliverer : P)
    (recipient : A → P) (atFault : P → Prop) (gravity : P → Nat)
    (firstTo : recipient first = chief) (secondTo : recipient second = pilate)
    (apart : chief ≠ pilate) (liable : atFault pilate ∧ atFault deliverer)
    (judgment : gravity pilate < gravity deliverer) :
    first ≠ second ∧ (atFault pilate ∧ atFault deliverer) ∧
    ¬ (∀ x y, atFault x → atFault y → gravity x = gravity y) := by
  have acts := TheDistinctAgentsAndEpistemicConditionsInTheAccounts.the_person_who_hands_someone_to_an_intermediary_need_not_be_the_direct_donor_to_the_final_recipient
    first second chief pilate recipient firstTo secondTo apart
  have compared := CommonLiabilityAndUnequalDisorders.christs_comparison_before_pilate_yields_two_wrongdoing_agents_whose_faults_are_unequal
    pilate deliverer atFault gravity liable judgment
  exact ⟨acts, compared⟩

/-- I-II.73.2 co. If all good in the subject were removed, neither the act nor its defect would survive. Aquinas applies this result to the substance of an act and the affection of its agent. -/
theorem a_surviving_disordered_choice_requires_some_good_in_its_subject
    {A T : Type} (act : A) (time : T) (existsAt disordered retains : A → T → Prop)
    (goodOfAct : ∀ a t, existsAt a t → retains a t)
    (subjectOfDisorder : ∀ a t, disordered a t → existsAt a t) :
    (¬ retains act time → ¬ existsAt act time ∧ ¬ disordered act time) ∧
    (disordered act time → existsAt act time ∧ retains act time) := by
  constructor
  · intro absent
    exact Prima.complete_destruction_of_the_subject_would_remove_the_privative_evil_along_with_every_remaining_good
      A T act time existsAt disordered retains absent goodOfAct subjectOfDisorder
  · intro fault
    have present := subjectOfDisorder act time fault
    exact ⟨present, goodOfAct act time present⟩

/-- I-II.73.2 co. and 73.7 co. Cicero allows more violated duties in a single deed while counting the particular offenses equal. The number of duties and the weight assigned to each enter different parts of the reckoning. -/
theorem equal_weight_per_breach_is_compatible_with_unequal_aggregates_in_ciceros_example
    (weight additional : Nat) (positive : 0 < weight) (several : 0 < additional) :
    weight < weight + additional * weight ∧
    ∃ each : Bool → Nat, each true = each false ∧ each false = weight := by
  have more : 0 < additional * weight := Nat.mul_pos several positive
  exact ⟨by omega, ⟨fun _ => weight, rfl, rfl⟩⟩

end Aquinas.TheComparisonBeforePilateAndTheGoodThatSurvivesInAnAct
