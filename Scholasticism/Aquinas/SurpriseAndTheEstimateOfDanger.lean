import Scholasticism.Aquinas.MoralFearObjects
import Scholasticism.Aquinas.MoralHope

namespace Aquinas.SurpriseAndTheEstimateOfDanger

/-- Preparation and appraisal are separate comparisons. A prepared
subject can see the same possible harm as manageable while its novelty
makes it look large to someone without the corresponding remedy. -/
theorem a_greater_appearance_and_the_loss_of_preparation_can_concur_in_the_same_surprise
    {E : Type} (sudden familiar : E) (unexpected prepared resists : E → Prop) (estimate : E → Nat)
    (arrival : unexpected sudden) (noTime : ∀ e, unexpected e → ¬ prepared e)
    (remedy : ∀ e, resists e → prepared e) (ready : resists familiar)
    (looksGreater : estimate familiar < estimate sudden) :
    (estimate familiar < estimate sudden ∧ ¬ resists sudden) ∧ (prepared familiar ∧ resists familiar) ∧
    ¬ (∀ e, ¬ prepared e → resists e) := by
  have vulnerable := MoralFearObjects.surprise_removes_time_to_prepare unexpected prepared resists sudden arrival noTime remedy
  exact ⟨⟨looksGreater,vulnerable⟩,⟨remedy familiar ready,ready⟩, fun all => vulnerable (all sudden (noTime sudden arrival))⟩

/-- The reply invokes experience insofar as it confers power. The earlier
article also allowed a setback to reduce hope through a corrected estimate. -/
theorem practice_can_aid_hope_and_remove_a_ground_of_fear_while_disappointment_can_reduce_hope
    {P : Type} (trained failed able expects hopeful overmatched : P → Prop) (skilled disappointed : P)
    (practice : trained skilled) (learns : ∀ p, trained p → able p) (setback : failed disappointed)
    (corrects : ∀ p, failed p → ¬ expects p) (object : ∀ p, hopeful p → expects p)
    (opportunity : ∀ p, able p → hopeful p) (mismatch : ∀ p, overmatched p → ¬ able p) :
    (able skilled ∧ hopeful skilled ∧ ¬ overmatched skilled) ∧ ¬ hopeful disappointed ∧ skilled ≠ disappointed := by
  have effects := MoralHope.experience_changes_hope_in_two_ways trained failed able expects hopeful skilled disappointed
    practice learns setback corrects object
  have hopefulNow := opportunity skilled effects.1
  exact ⟨⟨effects.1,hopefulNow,fun h => mismatch skilled h effects.1⟩,effects.2,fun eq => effects.2 (eq ▸ hopefulNow)⟩

/-- An abrupt change in one person's feeling and an unanticipated outcome
for its observer are distinct predicates. The objection holds only if
the observer's knowledge can be inferred from the speed of that change. -/
theorem sudden_anger_can_be_recognized_while_an_unexpected_outcome_can_follow_an_unhurried_change
    {E : Type} (abrupt quiet : E) (rapid publiclyVisible foreseen : E → Prop)
    (one : rapid abrupt ∧ publiclyVisible abrupt) (two : ¬ rapid quiet ∧ ¬ foreseen quiet)
    (signal : ∀ e, publiclyVisible e → foreseen e) :
    (rapid abrupt ∧ foreseen abrupt) ∧ (¬ rapid quiet ∧ ¬ foreseen quiet) ∧
      ¬ (∀ e, rapid e → ¬ foreseen e) ∧ ¬ (∀ e, ¬ foreseen e → rapid e) := by
  have seen := signal abrupt one.2
  exact ⟨⟨one.1,seen⟩,two,fun all => all abrupt one.1 seen,fun all => two.1 (all quiet two.2)⟩

/-- The source distinguishes habituation to a known bodily evil from
discovering a danger whose size had been underestimated. No single
ordering of the two appraisals covers both comparisons. -/
theorem reflection_can_reduce_the_first_estimate_in_one_case_and_reveal_greater_danger_in_another
    {E : Type} (known newlyUnderstood : E) (initial reconsidered : E → Nat)
    (habituation : reconsidered known < initial known) (discovery : initial newlyUnderstood < reconsidered newlyUnderstood) :
    (¬ (∀ e, reconsidered e ≤ initial e)) ∧ (¬ (∀ e, initial e ≤ reconsidered e)) ∧ known ≠ newlyUnderstood := by
  refine ⟨fun all => Nat.not_le_of_gt discovery (all newlyUnderstood),
    fun all => Nat.not_le_of_gt habituation (all known), ?_⟩
  intro eq
  subst newlyUnderstood
  exact Nat.lt_asymm habituation discovery

/-- Wealth and poverty are Aquinas's examples of adjacent contraries.
The goods available at the end of a change do not by themselves fix
how large the change seems against what had gone before. -/
theorem one_level_of_resources_can_be_a_gain_or_a_loss_against_different_prior_conditions
    (poor now rich : Nat) (rise : poor < now) (fall : now < rich) :
    (now - poor > 0 ∧ rich - now > 0) ∧
    (∃ earlier, earlier < now) ∧ (∃ earlier, now < earlier) ∧ poor ≠ rich := by
  exact ⟨⟨Nat.sub_pos_of_lt rise,Nat.sub_pos_of_lt fall⟩,⟨poor,rise⟩,⟨rich,fall⟩,Nat.ne_of_lt (Nat.lt_trans rise fall)⟩

/-- Cicero identifies sustained reflection as the relevant change in
grief over time. Equal elapsed time is compatible with different
outcomes if only one judgment has been revised. -/
theorem equal_time_since_two_losses_need_not_give_equal_relief_from_grief
    {P : Type} (reconsidered unchanged : P) (elapsed : P → Nat) (revised eased : P → Prop)
    (time : elapsed reconsidered = elapsed unchanged) (changes : revised reconsidered ∧ ¬ revised unchanged)
    (mechanism : ∀ p, eased p ↔ revised p) :
    (elapsed reconsidered = elapsed unchanged ∧ eased reconsidered ∧ ¬ eased unchanged) ∧
    ¬ (∀ a b, elapsed a = elapsed b → eased a → eased b) := by
  have relief := (mechanism reconsidered).2 changes.1
  have persists := fun h : eased unchanged => changes.2 ((mechanism unchanged).1 h)
  exact ⟨⟨time,relief,persists⟩,fun all => persists (all reconsidered unchanged time relief)⟩

/-- The Confessions distinguish the security a human seeks for loved
goods from Augustine's claim that nothing can unexpectedly take from
God what he loves. The scope of the threat depends on its subject. -/
theorem augustines_account_of_human_alarm_leaves_the_security_he_attributes_to_god_intact
    {P G : Type} (person god : P) (beloved : G) (loves exposed : P → G → Prop)
    (alarms : P → Prop) (attachment : loves person beloved)
    (surprise : exposed person beloved) (flight : ∀ p g, loves p g → exposed p g → alarms p)
    (secure : ∀ g, ¬ exposed god g) :
    (alarms person ∧ exposed person beloved) ∧ ¬ exposed god beloved ∧ person ≠ god := by
  exact ⟨⟨flight person beloved attachment surprise,surprise⟩,secure beloved,fun eq => secure beloved (eq ▸ surprise)⟩

end Aquinas.SurpriseAndTheEstimateOfDanger
