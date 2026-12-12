import Scholasticism.Aquinas.SupplementEnduringCareAndException

namespace Aquinas.Supplement

/-- ST Suppl. 67.3. Moses and the goodness of the law (objection 1). -/
theorem failure_to_prohibit_is_not_equivalent_to_approval_when_the_legislator_can_reasonably_foresee_a_graver_wrong_from_a_prohibition
    (E : Type)
    (lawgiver : E)
    (failsToProhibit endorses : E → Prop)
    (tolerance : failsToProhibit lawgiver ∧ ¬ endorses lawgiver)
    : ¬ (∀ x, failsToProhibit x → endorses x) := fun h => tolerance.2 (h lawgiver tolerance.1)

/-- ST Suppl. 67.3. Malachi and the inspiration of the prophets (objection 2). -/
theorem a_prophetic_imperative_can_establish_a_binding_command_only_if_its_intended_force_is_so_read
    (E : Type)
    (verse : E)
    (imperativeForm prescriptiveForce : E → Prop)
    (propheticForm : imperativeForm verse)
    (permissionReading : ¬ prescriptiveForce verse)
    : ¬ (∀ x, imperativeForm x → prescriptiveForce x) := fun h => permissionReading (h verse propheticForm)

/-- ST Suppl. 67.3. The comparison attributed to Chrysostom (objection 3). -/
theorem a_common_reason_for_two_permissions_does_not_require_identical_moral_status_of_both_permitted_acts
    (E : Type)
    (remarriage repudiation : E)
    (avoidsWorse : E → Prop)
    (approvalStatus : E → Nat)
    (sharedEnd : avoidsWorse remarriage ∧ avoidsWorse repudiation)
    (differentStanding : approvalStatus remarriage ≠ approvalStatus repudiation)
    : ¬ (∀ x y, avoidsWorse x → avoidsWorse y → approvalStatus x = approvalStatus y) := fun h => differentStanding (h remarriage repudiation sharedEnd.1 sharedEnd.2)

/-- ST Suppl. 67.3. Hardness of heart in Matthew (contrary argument 1). -/
theorem a_condition_that_occasions_a_permission_is_distinct_from_the_authority_that_might_excuse_the_act
    (E : Type)
    (hardness permission : E)
    (canExcuse : E → Prop)
    (notOfItself : ¬ canExcuse hardness)
    (secondOpinion : canExcuse permission)
    : hardness ≠ permission := fun h => notOfItself (h ▸ secondOpinion)

/-- ST Suppl. 67.3. The contrast in the text attributed to Chrysostom (contrary argument 2). -/
theorem tolerating_an_act_under_a_statute_does_not_itself_show_that_the_legislator_proposed_it_as_a_pattern_of_justice
    (E : Type)
    (act : E)
    (statutorilyTolerated exampleOfJustice : E → Prop)
    (patristicReading : statutorilyTolerated act ∧ ¬ exampleOfJustice act)
    : ¬ (∀ x, statutorilyTolerated x → exampleOfJustice x) := fun h => patristicReading.2 (h act patristicReading.1)

inductive InterpretationOfWrit where | externalPenaltyOnly | divinePermissionRemovesGuilt
def blameUnderWrit : InterpretationOfWrit → Bool × Bool
  | .externalPenaltyOnly => (true, false)
  | .divinePermissionRemovesGuilt => (false, false)
theorem the_two_readings_share_the_absence_of_an_external_penalty_but_differ_on_whether_divine_permission_removes_guilt :
    (∀ reading, (blameUnderWrit reading).2 = false) ∧
    (blameUnderWrit .externalPenaltyOnly).1 ≠ (blameUnderWrit .divinePermissionRemovesGuilt).1 := by
  constructor
  · intro reading
    cases reading <;> rfl
  · decide

/-- ST Suppl. 67.3. The conditions in the first reply (reply 1). -/
theorem the_sources_tolerance_argument_needs_both_a_lack_of_expected_correction_and_a_graver_alternative
    (E : Type)
    (prohibition : E)
    (likelyToCorrect risksWorse qualifiedTolerance : E → Prop)
    (noHope : ¬ likelyToCorrect prohibition)
    (worse : risksWorse prohibition)
    (prudentialRule : ∀ x, ¬ likelyToCorrect x → risksWorse x → qualifiedTolerance x)
    : qualifiedTolerance prohibition := prudentialRule prohibition noHope worse

/-- ST Suppl. 67.3. Inspiration and the kind of speech (reply 2). -/
theorem inspired_speech_and_permissive_force_are_compatible_in_the_reading_applied_to_malachi
    (E : Type)
    (verse : E)
    (inspired commandsRepudiation : E → Prop)
    (reading : inspired verse ∧ ¬ commandsRepudiation verse)
    : ¬ (∀ x, inspired x → commandsRepudiation x) := fun h => reading.2 (h verse reading.1)

/-- ST Suppl. 67.3. What the analogy preserves (reply 3). -/
theorem sharing_a_protective_purpose_is_weaker_than_sharing_every_feature_of_a_permission
    (E : Type)
    (one other : E)
    (protective qualifiesAsApproved : E → Prop)
    (commonPurpose : protective one ∧ protective other)
    (moralDifference : qualifiesAsApproved one ∧ ¬ qualifiesAsApproved other)
    : (protective one ∧ protective other) ∧ one ≠ other := ⟨commonPurpose, fun h => moralDifference.2 (h ▸ moralDifference.1)⟩

/-- ST Suppl. 67.3. The alternative reading’s answer to the first contrary (reply 4). -/
theorem a_special_permission_due_to_a_disabling_condition_can_differ_from_an_excuse_based_on_the_condition_alone
    (E : Type)
    (beneficiary : E)
    (conditionAloneExcuses permissionExcuses : E → Prop)
    (secondReading : ¬ conditionAloneExcuses beneficiary ∧ permissionExcuses beneficiary)
    : ¬ (∀ x, permissionExcuses x → conditionAloneExcuses x) := fun h => secondReading.1 (h beneficiary secondReading.2)

/-- ST Suppl. 67.3. What avoiding evil contributes (reply 5). -/
theorem the_absence_of_liability_on_the_second_reading_does_not_add_the_positive_honor_of_pursuing_a_greater_good
    (E : Type)
    (first second : E)
    (noLiability positiveHonor : E → Prop)
    (greaterGood : positiveHonor first)
    (avoidsWorse : noLiability second ∧ ¬ positiveHonor second)
    : ¬ (∀ x, noLiability x → positiveHonor x) ∧ positiveHonor first := ⟨fun h => avoidsWorse.2 (h second avoidsWorse.1), greaterGood⟩

end Aquinas.Supplement
