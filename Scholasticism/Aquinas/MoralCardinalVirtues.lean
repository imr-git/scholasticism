import Scholasticism.Aquinas.MoralVirtueSpecies

namespace Aquinas.MoralCardinalVirtues

/-- I-II.61.1. A habit affording a capacity for good use can lack the rectitude of appetite required of principal virtue. -/
theorem mere_facility_does_not_meet_the_cardinal_condition
    {H : Type}
    (facility directsUse principal : H → Prop)
    (art : H)
    (ability : facility art)
    (choice : ¬ directsUse art)
    (chief : ∀ h, principal h → directsUse h) :
    facility art ∧ ¬ principal art := ⟨ability, fun h => choice (chief art h)⟩

/-- Four formal tasks of practical reason in the classification of cardinal virtues. -/
inductive Task where
  | discern | renderDue | restrainImpulse | withstandWithdrawal
  deriving DecidableEq

inductive Cardinal where
  | prudence | justice | temperance | fortitude
  deriving DecidableEq

def chiefVirtue : Task → Cardinal
  | .discern => .prudence
  | .renderDue => .justice
  | .restrainImpulse => .temperance
  | .withstandWithdrawal => .fortitude

/-- I-II.61.2. Each cardinal virtue has exactly one corresponding task in this division. -/
theorem four_tasks_distinguish_four_virtues (v : Cardinal) :
    ∃ a, chiefVirtue a = v ∧ ∀ b, chiefVirtue b = v → b = a := by
  cases v with
  | prudence => exact ⟨.discern, rfl, fun b h => by cases b <;> cases h <;> rfl⟩
  | justice => exact ⟨.renderDue, rfl, fun b h => by cases b <;> cases h <;> rfl⟩
  | temperance => exact ⟨.restrainImpulse, rfl, fun b h => by cases b <;> cases h <;> rfl⟩
  | fortitude => exact ⟨.withstandWithdrawal, rfl, fun b h => by cases b <;> cases h <;> rfl⟩

/-- I-II.61.3. Standing firm in mortal danger realizes the general condition of firmness by reason. -/
theorem special_case_exemplifies_wider_fortitude
    {A : Type}
    (mortalDanger firm difficult exemplifies : A → Prop)
    (a : A)
    (danger : mortalDanger a)
    (steadfast : firm a)
    (priority : ∀ x, mortalDanger x → difficult x)
    (shared : ∀ x, difficult x → firm x → exemplifies x) :
    exemplifies a := shared a (priority a danger) steadfast

/-- I-II.61.4. Sharing a general condition of firmness leaves room for virtues with different principal objects. -/
theorem special_matter_distinguishes_cardinal_habits
    {H O : Type}
    (firm : H → Prop)
    (matter : H → O)
    (courage temperance : H)
    (first : firm courage)
    (second : firm temperance)
    (formalObjects : matter courage ≠ matter temperance) :
    firm courage ∧ firm temperance ∧ courage ≠ temperance := ⟨first, second, fun h => formalObjects (congrArg matter h)⟩

/-- I-II.61.5. The process of approach and attained likeness support distinct grades under a common divine exemplar. -/
theorem purification_and_attainment_name_different_stages
    {A : Type}
    (approaching attained imitates : A → Prop)
    (traveler blessed : A)
    (journey : approaching traveler)
    (incomplete : ∀ x, approaching x → ¬ attained x)
    (restInEnd : attained blessed)
    (imitation : ∀ x, attained x → imitates x) :
    traveler ≠ blessed ∧ imitates blessed := ⟨fun eq => incomplete traveler journey (eq ▸ restInEnd), imitation blessed restInEnd⟩

end Aquinas.MoralCardinalVirtues
