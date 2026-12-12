import Scholasticism.Aquinas.MoralHabitLoss
import Scholasticism.Aquinas.ReflectiveKnowledge

namespace Aquinas.TheForgottenConclusionAndTheContraryJudgment

/-- A habit may endure a lesser disturbance while a greater one removes it.
The patient's continuing identity distinguishes this from loss of the bearer. -/
theorem resistance_to_a_lesser_change_does_not_make_a_habit_inseparable
    {S : Type} (person : S) (t : Nat) :
    ∃ mild severe : S × Nat, mild.1 = person ∧ severe.1 = person ∧
      mild.2 < t+1 ∧ ¬ severe.2 < t+1 :=
  ⟨(person,t),(person,t+1),rfl,rfl,Nat.lt_succ_self _,Nat.lt_irrefl _⟩

/-- Disease ends both when the animal dies and when the living animal is
healed. The latter leaves the recipient of the former condition alive. -/
theorem death_and_recovery_end_the_same_disease_in_different_ways :
    let diseased := fun s : Bool × Bool => s.1 = true ∧ s.2 = true
    diseased (true,true) ∧ ¬ diseased (false,true) ∧ ¬ diseased (true,false) ∧
      (false,true).1 ≠ (true,false).1 := by decide

/-- For first principles the two routes of loss are excluded separately.
The incorruptibility of the bearer alone would leave the second route open. -/
theorem the_absence_of_a_contrary_to_both_intelligible_form_and_agent_excludes_direct_loss
    {H : Type} (lost bearerLost contraryForm contraryAgent : H → Prop) (principle : H)
    (exhaustion : ∀ h, lost h → bearerLost h ∨ (contraryForm h ∨ contraryAgent h))
    (subject : ¬ bearerLost principle) (form : ¬ contraryForm principle)
    (source : ¬ contraryAgent principle) : ¬ lost principle :=
  MoralHabitLoss.first_principles_resist_both_modes_of_loss lost bearerLost
    (fun h => contraryForm h ∨ contraryAgent h) principle exhaustion subject
    (fun contra => contra.elim form source)

/-- The intellectual root can survive the loss of a sensitive prerequisite.
If exercise requires that prerequisite, retained knowledge can be impeded. -/
theorem an_impeded_exercise_and_a_retained_intellectual_root_are_compatible
    {H : Type} (h : H) (intellectual bearerLost opposed lost : H → Prop)
    (seated : intellectual h) (secure : ∀ x, intellectual x → ¬ bearerLost x)
    (alternatives : ∀ x, lost x → bearerLost x ∨ opposed x) (undefeated : ¬ opposed h)
    (images thinking : Prop) (requiresImage : thinking → images) (blocked : ¬ images) :
    ¬ lost h ∧ ¬ thinking :=
  ⟨Prima.the_intellectual_component_of_science_survives_separation H h intellectual
      bearerLost opposed lost seated secure alternatives undefeated,
    fun use => blocked (requiresImage use)⟩

/-- The same term can enter affirmation and denial. Neither destruction of
the concept nor a rival simple species is needed for incompatible judgments. -/
theorem judging_a_good_to_be_good_and_denying_its_goodness_are_incompatible
    {Thing : Type} (good : Thing → Prop) (g : Thing) :
    ¬ (good g ∧ ¬ good g) := fun h => h.2 h.1

/-- A universal implication can support a deduction in one direction while
a sophistical reversal still has a true premise and a false conclusion. -/
theorem a_figure_with_true_terms_and_a_true_major_can_still_reason_invalidly :
    (∀ human animal : Prop, (human → animal) → human → animal) ∧
      ¬ (∀ human animal : Prop, (human → animal) → animal → human) :=
  ⟨fun _ _ h => h, fun reversed => reversed False True (fun _ => trivial) trivial⟩

/-- A contrary practical judgment must actually direct appetite to account
for a change of orientation. Ignorance, passion and choice are alternative
sources, not individually necessary, in the cases specified in the text. -/
inductive SourceOfJudgment where | ignorance | passion | choice

theorem the_three_sources_of_a_contrary_judgment_support_the_same_appetitive_conclusion
    (opposes : SourceOfJudgment → Prop) (moved : Prop)
    (effective : ∀ cause, opposes cause → moved)
    (caseGiven : opposes .ignorance ∨ opposes .passion ∨ opposes .choice) : moved :=
  caseGiven.elim (effective .ignorance) (fun cases => cases.elim (effective .passion) (effective .choice))

/-- Holding subject and cause fixed does not fix the pattern of exercise.
Continuous availability of occasions is illustrated by two times. -/
theorem a_difference_in_frequency_of_exercise_needs_no_difference_of_bearer
    {S : Type} (bearer : S) :
    ∃ moral study : S × (Bool → Prop), moral.1 = study.1 ∧ (∀ t, moral.2 t) ∧
      study.2 true ∧ ¬ study.2 false :=
  ⟨(bearer, fun _ => True),(bearer, fun t => t = true),rfl,fun _ => trivial,rfl,(by decide : false ≠ true)⟩

end Aquinas.TheForgottenConclusionAndTheContraryJudgment
