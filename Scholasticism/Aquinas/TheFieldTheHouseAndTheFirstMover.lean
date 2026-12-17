import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Lombard.GraceVirtueAndExerciseArguments

namespace Aquinas.TheFieldTheHouseAndTheFirstMover

/-- I–II.109.2 co., CT 38374; Sentences II.26 c.7, SCTA pl-l2d26c7-d1e111.
    Special assistance for merit and the first mover are distinct. The case
    is a naturally useful work actually done by a person in the fallen state. -/
theorem a_particular_work_of_fallen_nature_can_require_divine_motion_while_remaining_outside_the_range_of_meritorious_work
    {Agent Work : Type} (worker : Agent) (house : Work)
    (does moved : Agent → Work → Prop)
    (natural cooperates merits : Work → Prop) (wounded needsHealing : Agent → Prop)
    (useful : natural house) (building : does worker house) (ordinary : ¬ cooperates house)
    (merit : ∀ w, merits w → cooperates w)
    (firstMover : ∀ a w, does a w → moved a w)
    (condition : wounded worker) (medicine : ∀ a, wounded a → needsHealing a) :
    ((∃ w, natural w ∧ does worker w) ∧ needsHealing worker) ∧
      (∃ w, (natural w ∧ does worker w) ∧ moved worker w ∧ ¬ cooperates w) ∧
      ¬ (∀ w, (natural w ∧ does worker w) → merits w) := by
  have limited := Lombard.acting_before_cooperating_grace_leaves_room_for_divine_government_of_the_very_good_one_can_freely_choose
    house (fun w => natural w ∧ does worker w) merits cooperates (moved worker)
    ⟨useful, building⟩ ordinary merit (fun w h => firstMover worker w h.2)
  have patient := MoralNeedForGrace.a_particular_natural_good_does_not_establish_self_sufficiency
    (fun a => ∃ w, natural w ∧ does a w) wounded needsHealing worker
    ⟨house, useful, building⟩ condition medicine
  obtain ⟨exampleWork, accomplished, noMerit⟩ := limited.1
  exact ⟨patient, limited.2.1, fun universal => noMerit (universal exampleWork accomplished)⟩

/-- I–II.109.2 co. Aquinas distinguishes the healing of an already wounded
    nature from a power added to reach an end exceeding even intact nature. -/
theorem sufficiency_for_the_whole_natural_good_and_sufficiency_for_a_supernatural_work_have_different_limits
    {Condition : Type} (intact fallen : Condition)
    (completeNaturalFromNature wounded needsHealing elevated earnsLife : Condition → Prop)
    (integrity : completeNaturalFromNature intact)
    (injury : wounded fallen)
    (medicine : ∀ s, wounded s → needsHealing s)
    (impairment : ∀ s, needsHealing s → ¬ completeNaturalFromNature s)
    (proportion : ∀ s, earnsLife s → elevated s)
    (withoutElevation : ¬ elevated intact ∧ ¬ elevated fallen) :
    (completeNaturalFromNature intact ∧ ¬ earnsLife intact) ∧
      (¬ completeNaturalFromNature fallen ∧ needsHealing fallen ∧ ¬ earnsLife fallen) ∧
      intact ≠ fallen := by
  have healing := medicine fallen injury
  have lack := impairment fallen healing
  exact ⟨⟨integrity, fun merit => withoutElevation.1 (proportion intact merit)⟩,
    ⟨lack, healing, fun merit => withoutElevation.2 (proportion fallen merit)⟩,
    fun same => lack (same ▸ integrity)⟩

end Aquinas.TheFieldTheHouseAndTheFirstMover
