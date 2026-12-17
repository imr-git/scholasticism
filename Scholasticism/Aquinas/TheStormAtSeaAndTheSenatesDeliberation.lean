import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.TheStormAtSeaAndTheSenatesDeliberation

/-- The schools can agree about the same ordered movement while their
definitions give it different names. The intellectual act of consenting
and the movement of sensitive appetite are not the same act. -/
theorem an_ordered_movement_can_survive_both_accounts_of_what_virtue_excludes
    {A : Type} (sensitive ordered broad narrow consents : A → Prop) (emotion : A)
    (felt : sensitive emotion) (measure : ordered emotion) (usage : ∀ a, sensitive a → broad a)
    (disorder : ∀ a, narrow a → ¬ ordered a) (withoutAssent : ¬ consents emotion) :
    (broad emotion ∧ ¬ narrow emotion ∧ ¬ consents emotion) ∧ ¬ (∀ a, broad a → narrow a) := by
  have pair := MoralMeasuredPassion.two_senses_of_passion sensitive ordered broad narrow emotion felt measure usage disorder
  exact ⟨⟨pair.1,pair.2,withoutAssent⟩,fun same => pair.2 (same emotion pair.1)⟩

/-- In Gellius's storm a threatening appearance produces a start even
in the wise. The appearance can occur before the agent assents to it. -/
theorem the_wise_passengers_pallor_cannot_settle_whether_he_approved_the_appearance
    {P : Type} (wise startled accepts : P → Prop) (philosopher frightened : P)
    (sage : wise philosopher) (common : startled philosopher ∧ startled frightened)
    (withheld : ¬ accepts philosopher) (endorsed : accepts frightened) :
    (wise philosopher ∧ startled philosopher ∧ ¬ accepts philosopher) ∧
    philosopher ≠ frightened ∧ ¬ (∀ p, startled p → accepts p) := by
  exact ⟨⟨sage,common.1,withheld⟩,fun eq => withheld (eq ▸ endorsed),fun h => withheld (h philosopher common.1)⟩

/-- The health analogy excludes disorders of appetite from a sound
disposition. It leaves room for a regulated movement of appetite. -/
theorem the_exclusion_of_sickness_does_not_require_the_absence_of_all_affection
    {A : Type} (sensitive ordered disease : A → Prop) (movement : A)
    (present : sensitive movement) (right : ordered movement)
    (healthy : ∀ a, ordered a → ¬ disease a) :
    (∃ a, sensitive a ∧ ¬ disease a) ∧ ¬ (∀ a, sensitive a → disease a) := by
  have witness := MoralVirtuePassion.ordered_sensitive_movement_remains_a_passion
    sensitive ordered disease movement present right healthy
  obtain ⟨m,felt,sound⟩ := witness
  exact ⟨⟨m,felt,sound⟩,fun h => sound (h m felt)⟩

/-- A speaker in a dialectical exercise can offer a received account as an
example without giving it the force of the speaker's own determination. -/
theorem a_dialectical_example_of_impassibility_does_not_establish_its_unqualified_endorsement :
    let cited := fun (_claim : Bool) => True
    let determined := fun (claim : Bool) => claim = true
    (cited false ∧ ¬ determined false) ∧ (cited true ∧ determined true) ∧
    ¬ (∀ c, cited c → determined c) := by
  exact ⟨⟨trivial,by decide⟩,⟨trivial,rfl⟩,fun h => (by decide : false ≠ true) (h false trivial)⟩

/-- Being present before rational judgment is distinguished from bearing
it away with assent; a movement commanded after judgment can assist execution. -/
theorem an_antecedent_motion_without_consent_differs_from_interference_and_a_commanded_motion_can_help
    {A : Type} (before assented commanded hinders helps : A → Prop) (start sway courage : A)
    (begins : before start ∧ ¬ assented start) (prevails : before sway ∧ assented sway)
    (acts : commanded courage) (blocks : ∀ a, before a → assented a → hinders a)
    (executes : ∀ a, commanded a → helps a) :
    (before start ∧ ¬ (before start ∧ assented start)) ∧ hinders sway ∧ helps courage ∧
    ¬ (∀ a, before a → assented a) := by
  exact ⟨⟨begins.1,fun h => begins.2 h.2⟩,blocks sway prevails.1 prevails.2,executes courage acts,
    fun h => begins.2 (h start begins.1)⟩

end Aquinas.TheStormAtSeaAndTheSenatesDeliberation
