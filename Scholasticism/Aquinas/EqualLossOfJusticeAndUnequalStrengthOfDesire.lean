import Scholasticism.Aquinas.TheLiabilityOfConcupiscenceAndTheOrderOfThePowers

namespace Aquinas.EqualLossOfJusticeAndUnequalStrengthOfDesire

/-- I-II.82.4, arg. 1. The objection takes the observable difference in proneness to desire as a difference of the inherited condition itself. -/
theorem unequal_readiness_for_an_act_implies_an_unequal_original_defect_only_if_readiness_is_a_measure_of_that_defect
    {P G : Type}
    (one other : P)
    (readiness defect : P → G)
    (unequal : readiness one ≠ readiness other)
    (calibration : ∀ p q, defect p = defect q → readiness p = readiness q) :
    defect one ≠ defect other := fun h => unequal (calibration _ _ h)

/-- I-II.82.4, ad 1. Differences of bodily constitution affect the strength of a power once the bond of justice is gone. Lombard similarly distinguishes an equal outcome in his infant cases from equality in natural endowment. -/
theorem unequal_natural_dispositions_can_produce_unequal_readiness_after_the_common_restraint_has_been_lost_to_the_same_extent
    {P G C : Type}
    (one other : P)
    (strength readiness : P → G)
    (loss : P → C)
    (unequal : strength one ≠ strength other)
    (common : loss one = loss other)
    (response : ∀ p, readiness p = strength p) :
    (loss one = loss other ∧ readiness one ≠ readiness other) ∧ ¬ (∀ p q, loss p = loss q → strength p = strength q) := by
  have r := Lombard.equality_of_outcome_in_the_infant_cases_does_not_imply_equal_natural_gifts one other strength loss unequal common
  exact ⟨⟨common,fun e => unequal ((response _).symm.trans (e.trans (response _)))⟩,r⟩

/-- I-II.82.4, arg. 2. The objection uses variable severity of bodily illness as a pattern for a disorder of nature; the premise extending variation to every such disorder is made explicit. -/
theorem the_fact_that_some_disordered_dispositions_admit_degrees_extends_to_the_original_defect_only_by_a_generalization_about_their_causes
    {D : Type}
    (illness original : D)
    (disorder gradable : D → Prop)
    (analogy : disorder illness ∧ gradable illness)
    (condition : disorder original)
    (transfer : ∀ d e, disorder d → gradable d → disorder e → gradable e) :
    gradable original := transfer _ _ analogy.1 analogy.2 condition

/-- I-II.82.4, ad 2. Aquinas’s medical comparison allows variation in intensity and proximity within one kind of fever. The differential cause explains why that analogy cannot establish degrees in every case of the same kind. -/
theorem the_same_medieval_diagnostic_kind_of_fever_is_consistent_with_unequal_causal_severity_whereas_the_cause_at_issue_in_original_loss_is_equal
    {C G : Type}
    (feverA feverB childA childB : C)
    (strength : C → G)
    (sameKind : C → C → Prop)
    (fevers : sameKind feverA feverB)
    (variation : strength feverA ≠ strength feverB)
    (children : sameKind childA childB)
    (equality : strength childA = strength childB) :
    (∃ a b, sameKind a b ∧ strength a ≠ strength b) ∧ (∃ a b, sameKind a b ∧ strength a = strength b) ∧ ¬ (∀ a b, sameKind a b → strength a ≠ strength b) := ⟨⟨feverA,feverB,fevers,variation⟩,⟨childA,childB,children,equality⟩,fun all => all _ _ children equality⟩

/-- I-II.82.4, arg. 3. The objector cites Augustine on the condition transmitted to the child, then supposes differently intense occurrences produce correspondingly different inherited degrees. -/
theorem different_degrees_of_parental_desire_transfer_to_the_inherited_condition_only_if_the_transmission_preserves_the_difference_of_actual_desire
    {P G : Type}
    (one other : P)
    (actual inherited : P → G)
    (variation : actual one ≠ actual other)
    (scaling : ∀ p q, actual p ≠ actual q → inherited p ≠ inherited q) :
    inherited one ≠ inherited other := scaling _ _ variation

/-- I-II.82.4, ad 3. The reply supposes an exceptional divine gift preventing the sensation of disordered desire on one occasion. It leaves the structural absence of original justice and the account of transmission in place. -/
theorem the_stipulated_absence_of_any_disordered_feeling_in_an_act_of_generation_does_not_remove_the_habitual_condition_on_aquinas_account
    {P : Type}
    (parent : P)
    (lacksBond feelsDisorder transmits : P → Prop)
    (condition : lacksBond parent)
    (gift : ¬ feelsDisorder parent)
    (generation : ∀ p, lacksBond p → transmits p) :
    (transmits parent ∧ ¬ feelsDisorder parent) ∧ ¬ (∀ p, transmits p → feelsDisorder p) := by
  have h := generation _ condition
  exact ⟨⟨h,gift⟩,fun all => gift (all _ h)⟩

/-- I-II.82.4, s. c.. Aquinas argues from equal participation in the nature. The deduction depends on restricting the measure to the inherited condition understood under that aspect. -/
theorem the_counterauthority_requires_the_fault_considered_as_a_condition_of_the_common_nature_to_follow_the_same_measure_as_that_nature
    {P N G : Type}
    (one other : P)
    (nature : P → N)
    (measure : N → G)
    (condition : P → G)
    (common : nature one = nature other)
    (account : ∀ p, condition p = measure (nature p)) :
    condition one = condition other := (account _).trans ((congrArg measure common).trans (account _).symm)

/-- I-II.82.4, co.. The two measures are the total loss of the same gift and relation to the same first parental source. Equality in these respects entails no equality of independently variable later dispositions. -/
theorem complete_privation_and_reference_to_the_same_first_source_make_the_two_respects_of_the_inherited_condition_equal
    {P G O : Type}
    (one other : P)
    (remaining : P → G)
    (noneLeft : G)
    (deprived : P → Prop)
    (origin : P → O)
    (adam : O)
    (first : deprived one)
    (second : deprived other)
    (totality : ∀ p, deprived p → remaining p = noneLeft)
    (descent : origin one = adam ∧ origin other = adam) :
    (remaining one = remaining other ∧ origin one = origin other) ∧ ¬ (remaining one ≠ remaining other ∨ origin one ≠ origin other) := by
  have r := Aquinas.MoralOriginalDisorder.a_whole_privation_gives_no_unequal_remainders remaining noneLeft deprived one other first second totality
  have line := descent.1.trans descent.2.symm
  exact ⟨⟨r,line⟩,fun h => h.elim (fun n => n r) (fun n => n line)⟩

end Aquinas.EqualLossOfJusticeAndUnequalStrengthOfDesire
