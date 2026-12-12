import Scholasticism.Aquinas.MoralCardinalVirtues

namespace Aquinas.TheFourCornersAndTheFourSubjects

open MoralCardinalVirtues

inductive Subject where
  | practicalReason | will | concupiscible | irascible
  deriving DecidableEq

def office : Subject → Task
  | .practicalReason => .discern
  | .will => .renderDue
  | .concupiscible => .restrainImpulse
  | .irascible => .withstandWithdrawal

def seat : Cardinal → Subject
  | .prudence => .practicalReason
  | .justice => .will
  | .temperance => .concupiscible
  | .fortitude => .irascible

/-- The rational tasks and the principal subjects independently enumerate
the same four perfections. Moving round either correspondence returns to
the starting point. -/
theorem the_formal_office_and_the_principal_subject_give_the_same_cardinal_classification
    (v : Cardinal) (s : Subject) :
    (∃ t, chiefVirtue t = v ∧ ∀ u, chiefVirtue u = v → u = t) ∧
    chiefVirtue (office (seat v)) = v ∧ seat (chiefVirtue (office s)) = s := by
  exact ⟨MoralCardinalVirtues.four_tasks_distinguish_four_virtues v,by cases v <;> rfl,by cases s <;> rfl⟩

/-- One generic appetite in the two-principle account admits three subjects
of distinct formal tasks. They send the reasoned order to an outward act,
restrain an impulse, and resist a withdrawal. -/
theorem participating_in_reason_brings_together_three_subjects_with_distinct_virtues :
    let participates := fun s : Subject => s ≠ .practicalReason
    (participates .will ∧ participates .concupiscible ∧ participates .irascible) ∧
    (chiefVirtue (office .will) ≠ chiefVirtue (office .concupiscible) ∧
     chiefVirtue (office .concupiscible) ≠ chiefVirtue (office .irascible) ∧
     chiefVirtue (office .will) ≠ chiefVirtue (office .irascible)) := by decide

/-- Prudence can direct all other cardinal virtues while justice remains
principal in its own office. A global order of direction and the local
primacy within an office answer different questions. -/
theorem overall_direction_by_prudence_leaves_principality_in_the_several_offices
    (directs : Cardinal → Cardinal → Prop) (direction : ∀ v, v ≠ .prudence → directs .prudence v) :
    directs .prudence .justice ∧ (chiefVirtue .renderDue = .justice ∧ chiefVirtue .discern = .prudence) ∧
    ¬ (∀ t, chiefVirtue t = .prudence) :=
  ⟨direction _ (by decide),⟨rfl,rfl⟩,fun all => (by decide : chiefVirtue .renderDue ≠ .prudence) (all .renderDue)⟩

/-- A real precedence between two subordinate virtues supplies no fifth
cardinal office when their subjects and formal tasks both reduce to the
four in the preceding division. -/
theorem a_precedence_within_a_cardinal_kind_does_not_add_another_principal_office
    {H : Type} (kind : H → Cardinal) (morePrincipal : H → H → Prop) (a b : H) (higher : morePrincipal a b)
    (same : kind a = kind b) :
    morePrincipal a b ∧ (seat (kind a) = seat (kind b) ∧ office (seat (kind a)) = office (seat (kind b))) ∧
    (∀ x, ∃ t, chiefVirtue t = kind x) := by
  refine ⟨higher,⟨congrArg seat same,congrArg (fun v => office (seat v)) same⟩,?_⟩
  intro x
  exact ⟨office (seat (kind x)),(the_formal_office_and_the_principal_subject_give_the_same_cardinal_classification (kind x) .will).2.1⟩

/-- Gregory's image treats the four supports as conditions of integrity.
If one is absent the whole lacks that integrity; a support on its own is
insufficient wherever a different necessary support fails. -/
theorem gregorys_four_supports_require_more_than_one_corner_for_the_integrity_of_the_whole
    {W : Type} (sound : W → Prop) (supports : W → Cardinal → Prop) (w : W)
    (necessary : ∀ x, sound x → ∀ v, supports x v) (present : supports w .prudence) (missing : ¬ supports w .fortitude) :
    ¬ sound w ∧ ¬ (∀ x, supports x .prudence → sound x) :=
  ⟨fun h => missing (necessary w h .fortitude),fun h => missing (necessary w (h w present) .fortitude)⟩

end Aquinas.TheFourCornersAndTheFourSubjects
