import Scholasticism.Aquinas.SupplementNaturalEndsAndPrintedReplies

namespace Aquinas.Supplement

/-- ST Suppl. 65.2. What is everywhere the same in natural justice (objection 1). -/
theorem a_rule_having_uniform_force_implies_an_identical_conclusion_in_every_period_only_if_its_application_is_unconditional
    (E : Type)
    (former later : E)
    (prohibited : E → Prop)
    (presentRestriction : prohibited later)
    (claimedUniformity : ∀ x y, prohibited x → prohibited y)
    : prohibited former := claimedUniformity later former presentRestriction

/-- ST Suppl. 65.2. The objector’s two alternatives (objection 2). -/
theorem the_dilemma_between_intrinsic_permission_and_dispensation_requires_an_independent_argument_against_each_disjunct
    (E : Type)
    (caseAtIssue : E)
    (intrinsicallyPermitted dispensed permissible : E → Prop)
    (alternatives : permissible caseAtIssue → intrinsicallyPermitted caseAtIssue ∨ dispensed caseAtIssue)
    (notIntrinsic : ¬ intrinsicallyPermitted caseAtIssue)
    (noExceptionClaim : ¬ dispensed caseAtIssue)
    : ¬ permissible caseAtIssue := fun h => (alternatives h).elim notIntrinsic noExceptionClaim

/-- ST Suppl. 65.2. The demand for an identifiable grant (objection 3). -/
theorem absence_of_a_written_grant_excludes_a_dispensation_only_if_every_valid_grant_must_be_written
    (E : Type)
    (patriarch : E)
    (writtenGrant dispensation : E → Prop)
    (record : ¬ writtenGrant patriarch)
    (proposedForm : ∀ x, dispensation x → writtenGrant x)
    : ¬ dispensation patriarch := fun h => record (proposedForm patriarch h)

/-- ST Suppl. 65.2. Persistence of the alleged ground (objection 4). -/
theorem an_earlier_grant_would_carry_over_only_if_the_condition_grounding_it_really_persisted_in_the_later_period
    (E : Type)
    (old newTime : E)
    (sameGround : E → E → Prop)
    (grantApplies : E → Prop)
    (earlierGrant : grantApplies old)
    (claimedContinuity : sameGround old newTime)
    (transfer : ∀ x y, grantApplies x → sameGround x y → grantApplies y)
    : grantApplies newTime := transfer old newTime earlierGrant claimedContinuity

/-- ST Suppl. 65.2. Which good has priority (objection 5). -/
theorem an_appeal_to_a_hierarchy_of_goods_depends_on_specifying_what_the_good_of_offspring_includes
    (E : Type)
    (offspring fidelity : E)
    (rankedValue : E → Nat)
    (mayDiscountInFavor : E → E → Prop)
    (assumedOrdering : rankedValue offspring < rankedValue fidelity)
    (priority : ∀ x y, rankedValue x < rankedValue y → ¬ mayDiscountInFavor y x)
    : ¬ mayDiscountInFavor fidelity offspring := priority offspring fidelity assumedOrdering

/-- ST Suppl. 65.2. Galatians and Deuteronomy read together (contrary argument 1). -/
theorem treating_a_scriptural_statute_as_corrective_yields_the_claimed_permission_from_silence_only_with_a_further_premise_about_what_it_would_prohibit
    (E : Type)
    (arrangement : E)
    (transgression expresslyProhibited : E → Prop)
    (deuteronomicCase : ¬ expresslyProhibited arrangement)
    (readingOfLegislativePurpose : ∀ x, transgression x → expresslyProhibited x)
    : ¬ transgression arrangement := fun h => deuteronomicCase (readingOfLegislativePurpose arrangement h)

/-- ST Suppl. 65.2. The examples of Jacob and David (contrary argument 2). -/
theorem the_patriarchal_examples_establish_a_historical_instance_only_if_the_particular_practice_is_treated_as_approved
    (E : Type)
    (jacob david : E)
    (pluralHousehold acceptedInThisRespect : E → Prop)
    (jacobCase : pluralHousehold jacob ∧ acceptedInThisRespect jacob)
    (davidCase : pluralHousehold david ∧ acceptedInThisRespect david)
    : (∃ x, pluralHousehold x ∧ acceptedInThisRespect x) ∧ pluralHousehold david := ⟨⟨jacob, jacobCase⟩, davidCase.1⟩

def permittedAsExceptionalDispensation
    (assessment : NaturalPreceptAssessment) (exceptionalNeed hasGrant : Bool) : Bool :=
  match assessment with
  | .derivedPrecept => exceptionalNeed && hasGrant
  | .noObstruction | .primaryPrecept => false
theorem an_exception_to_a_derived_marital_precept_requires_both_the_relevant_situation_and_authorization_under_the_rule
    (assessment : NaturalPreceptAssessment) (need grant : Bool) :
    permittedAsExceptionalDispensation assessment need grant = true ↔
      assessment = .derivedPrecept ∧ need = true ∧ grant = true := by
  cases assessment <;> cases need <;> cases grant <;> simp [permittedAsExceptionalDispensation]

/-- ST Suppl. 65.2. The example of ambidexterity (reply 1). -/
theorem a_contingent_exception_is_compatible_with_a_disposition_which_normally_produces_the_expected_result
    (E : Type)
    (ordinary exceptional : E)
    (naturalDisposition ordinaryEffect : E → Prop)
    (dispositionInBoth : naturalDisposition ordinary ∧ naturalDisposition exceptional)
    (effectVaries : ordinaryEffect ordinary ∧ ¬ ordinaryEffect exceptional)
    : ¬ (∀ x, naturalDisposition x → ordinaryEffect x) ∧ ordinaryEffect ordinary := ⟨fun h => effectVaries.2 (h exceptional dispositionInBoth.2), effectVaries.1⟩

/-- ST Suppl. 65.2. Beyond an ordinary rule and against it (reply 2). -/
theorem an_exception_outside_a_rules_ordinary_scope_does_not_contradict_what_the_rule_affirms_within_its_scope
    (E : Type)
    (exceptionCase : E)
    (withinOrdinaryScope subvertsRule : E → Prop)
    (outside : ¬ withinOrdinaryScope exceptionCase)
    (contradictionRequiresScope : ∀ x, subvertsRule x → withinOrdinaryScope x)
    : ¬ subvertsRule exceptionCase := fun h => outside (contradictionRequiresScope exceptionCase h)

/-- ST Suppl. 65.2. Law impressed on the heart (reply 3). -/
theorem a_grant_communicated_internally_is_consistent_with_the_absence_of_a_written_instrument
    (E : Type)
    (grant : E)
    (internallyCommunicated writtenLaw : E → Prop)
    (modeOfGrant : internallyCommunicated grant ∧ ¬ writtenLaw grant)
    : ¬ (∀ x, internallyCommunicated x → writtenLaw x) := fun h => modeOfGrant.2 (h grant modeOfGrant.1)

/-- ST Suppl. 65.2. The change attributed to the coming of Christ (reply 4). -/
theorem a_change_from_descent_as_the_needed_means_of_propagation_to_preaching_across_peoples_defeats_the_premise_of_an_unchanged_need
    (E : Type)
    (before after : E)
    (relianceOnDescent universalSpiritualPropagation : E → Prop)
    (earlierDependence : relianceOnDescent before)
    (laterDispensation : ¬ relianceOnDescent after ∧ universalSpiritualPropagation after)
    : before ≠ after ∧ universalSpiritualPropagation after := ⟨fun h => laterDispensation.1 (h ▸ earlierDependence), laterDispensation.2⟩

/-- ST Suppl. 65.2. The good of offspring and a residual signification (reply 5). -/
theorem loss_of_the_sign_of_numerical_unity_does_not_exclude_a_distinct_signification_of_grades_in_either_state_of_the_church
    (E : Type)
    (union : E)
    (signifiesNumericalUnity signifiesGradesHere signifiesGradesInGlory : E → Prop)
    (lossOfUnitySign : ¬ signifiesNumericalUnity union)
    (grades : signifiesGradesHere union ∧ signifiesGradesInGlory union)
    : ¬ (∀ x, ¬ signifiesNumericalUnity x → ¬ signifiesGradesInGlory x) ∧ signifiesGradesHere union := ⟨fun h => h union lossOfUnitySign grades.2, grades.1⟩

end Aquinas.Supplement
