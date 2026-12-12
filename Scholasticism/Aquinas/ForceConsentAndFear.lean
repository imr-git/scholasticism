import Scholasticism.Aquinas.OmissionAndElicitedWilling

namespace Aquinas.ForceConsentAndFear

/-- I–II.6.5 arg. 1 and ad 1. Carry the elicited and executive distinction of article 4 into the case of restraint. -/
theorem force_can_defeat_the_execution_of_a_command_without_making_the_command_itself_involuntary {Act : Type}
    (will walk : Act)
    (elicited inclined forced blocked executes : Act → Prop)
    (commands : Act → Act → Prop)
    (elicitation : elicited will)
    (issued : commands will walk)
    (restraint : blocked walk)
    (obstruction : ∀ a, blocked a → ¬ executes a)
    (source : ∀ a, elicited a → inclined a)
    (external : ∀ a, forced a → ¬ inclined a) :
    ¬ executes walk ∧ ¬ forced will ∧ commands will walk := by
  obtain ⟨cmd, free, hindered⟩ := Aquinas.OmissionAndElicitedWilling.restraint_of_an_executive_power_can_leave_the_elicited_command_intact will walk elicited inclined forced blocked executes commands elicitation issued restraint obstruction source external
  exact ⟨hindered, free, cmd⟩

/-- I–II.6.5 arg. 2 and ad 2. Passive consent is sufficient participation even when the patient contributes no executive action. -/
theorem willing_to_receive_another_persons_action_is_a_contribution_by_the_patient {Person : Type}
    (patient : Person)
    (acts consents participates forced : Person → Prop)
    (noExecution : ¬ acts patient)
    (willing : consents patient)
    (reception : ∀ p, consents p → participates p)
    (forceRule : ∀ p, forced p → ¬ participates p) :
    ¬ acts patient ∧ participates patient ∧ ¬ forced patient ∧ ¬ (∀ p, ¬ acts p → forced p) := by
  have part := reception patient willing
  have unforced : ¬ forced patient := fun f => forceRule patient f part
  exact ⟨noExecution, part, unforced, fun all => unforced (all patient noExecution)⟩

/-- I–II.6.5 arg. 3 and ad 3. Bending a limb or raising the heavy body can oppose one local disposition while the animal moves by appetite. -/
theorem the_motion_of_a_member_and_the_motion_of_the_whole_have_different_measures {Motion Subject : Type}
    (member whole : Subject)
    (movement : Motion)
    (contrary conforms : Subject → Motion → Prop)
    (resistance : contrary member movement)
    (appetite : conforms whole movement)
    (opposition : ∀ s m, conforms s m → ¬ contrary s m) :
    contrary member movement ∧ ¬ contrary whole movement ∧ member ≠ whole := by
  have no := opposition whole movement appetite
  exact ⟨resistance, no, fun same => no (same ▸ resistance)⟩

/-- I–II.6.5 s.c. and co. External force defeats an intrinsic inclination. In a knowing subject the relevant opposition is to the will. -/
theorem a_knowing_subject_under_force_supplies_an_instance_for_the_authorities {Act : Type}
    (a : Act)
    (forced opposed knowing againstWill involuntary : Act → Prop)
    (extrinsic : ∀ x, forced x → opposed x)
    (sensitive : ∀ x, knowing x → opposed x → againstWill x)
    (refusal : ∀ x, againstWill x → involuntary x)
    (force : forced a)
    (knows : knowing a) :
    ∃ x, forced x ∧ knowing x ∧ involuntary x := by
  exact ⟨a, force, knows, Aquinas.MoralVoluntary.violence_and_involuntariness forced opposed knowing againstWill involuntary a extrinsic sensitive refusal force knows⟩

/-- I–II.6.6 arg. 1 and ad 1. The fearful choice of a means contributes to its occurrence and excludes pure force. -/
theorem the_means_chosen_under_fear_fails_the_no_contribution_test_for_force {Object : Type}
    (means evil : Object)
    (repels : Object → Object → Prop)
    (feared willing contribution forced : Object → Prop)
    (danger : feared evil)
    (remedy : repels means evil)
    (choosesRemedy : ∀ m e, feared e → repels m e → willing m)
    (contributes : ∀ m, willing m → contribution m)
    (violence : ∀ m, forced m → ¬ contribution m) :
    willing means ∧ contribution means ∧ ¬ forced means := by
  have h := choosesRemedy means evil danger remedy
  exact ⟨h, contributes means h, fun f => violence means f (contributes means h)⟩

/-- I–II.6.6 arg. 2, s.c., co. and ad 2. Compare losses from the available courses. The same cargo loss can change rank. -/
theorem the_order_between_preserving_life_and_preserving_cargo_reverses_the_comparison_in_a_storm
    (cargoLoss wreckLoss : Nat)
    (valuable : 0 < cargoLoss)
    (peril : cargoLoss < wreckLoss) :
    (cargoLoss < wreckLoss ∧ ¬ wreckLoss < cargoLoss) ∧ (0 < cargoLoss ∧ ¬ cargoLoss < 0) := by
  exact ⟨⟨peril, Nat.not_lt_of_ge (Nat.le_of_lt peril)⟩, valuable, Nat.not_lt_zero cargoLoss⟩

/-- I–II.6.6. Lower cost indicates the course chosen in this illustration. -/
def cargoCost (storm jettison : Bool) : Nat :=
  if jettison then 1 else if storm then 2 else 0

/-- I–II.6.6 arg. 3, co. and ad 3. Compute the comparison in each situation. -/
theorem jettison_is_preferred_in_the_actual_storm_and_rejected_under_the_counterfactual_calm :
    cargoCost true true < cargoCost true false ∧ cargoCost false false < cargoCost false true ∧ ¬ (∀ s, cargoCost s true < cargoCost s false) := by
  refine ⟨by decide, by decide, ?_⟩
  intro all
  have wrong := all false
  exact (by decide : ¬ cargoCost false true < cargoCost false false) wrong

/-- I–II.6.6 s.c., co. and ad 3. Aquinas gives logical priority to the situated act. Removing the danger describes a different circumstance. -/
theorem a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal {Act Situation : Type}
    (storm calm : Situation)
    (cargo : Act)
    (chooses refuses : Situation → Act → Prop)
    (actual : chooses storm cargo)
    (otherwise : refuses calm cargo)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses storm cargo ∧ storm ≠ calm ∧ ¬ (∀ s, chooses s cargo) := by
  obtain ⟨choice, rejected, distinct⟩ := Aquinas.MoralVoluntary.fear_changes_the_circumstances_of_choice chooses refuses storm calm cargo actual otherwise opposition
  exact ⟨choice, distinct, fun all => rejected (all calm)⟩

/-- I–II.6.5 arg. 2. A purported violent instance without sorrow would defeat the general rule if involuntariness entailed sorrow. -/
theorem the_objection_from_absence_of_sorrow_depends_on_the_classification_of_the_case_as_violent {Act : Type}
    (a : Act)
    (saidViolent involuntary sorrow : Act → Prop)
    (supposed : saidViolent a)
    (withoutSorrow : ¬ sorrow a)
    (signOfSorrow : ∀ x, involuntary x → sorrow x) :
    ¬ (∀ x, saidViolent x → involuntary x) := by
  exact fun all => withoutSorrow (signOfSorrow a (all a supposed))

/-- I–II.6.6 arg. 2. The heat analogy works if willingness is invariant under change of circumstances. Reversal of choice rules out this very premise. -/
theorem an_absolute_property_would_persist_when_the_danger_is_added {Situation : Type}
    (calm storm : Situation)
    (unwilling : Situation → Prop)
    (abstracted : unwilling calm)
    (situated : ¬ unwilling storm) :
    ((∀ s t, unwilling s → unwilling t) → unwilling storm) ∧ ¬ (∀ s t, unwilling s → unwilling t) := by
  exact ⟨fun invariant => invariant calm storm abstracted, fun invariant => situated (invariant calm storm abstracted)⟩

end Aquinas.ForceConsentAndFear
