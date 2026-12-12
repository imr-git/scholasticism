import Scholasticism.Aquinas.MoralDaring
import Scholasticism.Aquinas.WithdrawalFromADesiredGood

namespace Aquinas.TheOppositesOfFear
open MoralPassions TwoGroundsOfOpposition WithdrawalFromADesiredGood

/-- I–II.45.1 ad 1. In a model with ordered and disordered movements
of daring, adding disorder narrows the extension of the name. -/
theorem the_movement_named_by_daring_can_be_common_to_a_reasonable_act_and_a_vicious_one :
    ∃ approaches ordered vicious : Bool → Prop,
      (∀ x, vicious x ↔ approaches x ∧ ¬ ordered x) ∧
      (∃ x, approaches x ∧ ordered x ∧ ¬ vicious x) ∧
      (∃ x, approaches x ∧ vicious x) := by
  refine ⟨fun _ => True,fun b => b = true,fun b => b = false,?_,
    ⟨true,trivial,rfl,by decide⟩,⟨false,trivial,rfl⟩⟩
  intro x
  cases x <;> decide

/-- Augustine transcribes Cicero's distinction between a vice resembling
confidence and an opposite vice. Both can be things to avoid. -/
theorem two_vices_can_be_equally_avoidable_while_only_one_is_the_contrary_of_confidence
    {H : Type} (rash distrust : H) (resembles contrary vicious avoid : H → Prop)
    (near : resembles rash ∧ ¬ contrary rash) (opposite : contrary distrust)
    (faults : vicious rash ∧ vicious distrust) (rule : ∀ h, vicious h → avoid h) :
    (avoid rash ∧ resembles rash ∧ ¬ contrary rash) ∧ (avoid distrust ∧ contrary distrust) ∧
    ¬ (∀ h, avoid h → contrary h) := by
  have first := rule rash faults.1
  exact ⟨⟨first,near⟩,⟨rule distrust faults.2,opposite⟩,fun all => near.2 (all rash first)⟩

/-- The two earlier articles supply the attested instances and the
single-valuedness of the comparison once its ground is fixed. -/
theorem fixing_the_ground_picks_out_daring_or_hope_as_the_unique_attested_opposite_of_fear :
    (∀ p, AttestedContrast .opposedObjects .fear p ↔ p = .hope) ∧
    (∀ p, AttestedContrast .directionAboutOneObject .fear p ↔ p = .daring) ∧
    (Passion.hope ≠ Passion.daring) := by
  obtain ⟨objects,_,direction,_⟩ := fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them
  constructor
  · intro p
    exact ⟨fun h => (Option.some.inj (fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued h).1).symm,
      fun eq => eq ▸ objects⟩
  · refine ⟨?_,by decide⟩
    intro p
    exact ⟨fun h => (Option.some.inj (fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued h).1).symm,
      fun eq => eq ▸ direction⟩

/-- A scale for the example only. Complete withdrawal and approach are
maximally separated by orientation even though their object is the same. -/
inductive Bearing where | retreat | rest | approach
  deriving DecidableEq
def position : Bearing → Nat
  | .retreat => 0 | .rest => 1 | .approach => 2
def interval (x y : Bearing) : Nat := position x - position y + (position y - position x)

theorem maximal_separation_of_direction_is_compatible_with_one_and_the_same_arduous_object :
    paired .fear = some .daring ∧ objectOf .fear = objectOf .daring ∧
    (∀ b, interval .retreat b ≤ interval .retreat .approach) ∧
    (∀ b, interval .retreat b = interval .retreat .approach ↔ b = .approach) := by
  have pair := MoralDaring.fear_and_daring_pair
  exact ⟨pair.1,pair.2,fun b => by cases b <;> decide,fun b => by cases b <;> decide⟩

/-- Augustine q.34 compares tranquillity in the blessed, rashness, and
a body's insensibility. A simple negation holds in all three cases. -/
inductive Example where | blessed | rash | lifeless | frightened
  deriving DecidableEq
def isAfraid (x : Example) : Prop := x = .frightened
def isRash (x : Example) : Prop := x = .rash
def hasSensation (x : Example) : Prop := x ≠ .lifeless

theorem fearlessness_alone_determines_neither_positive_daring_nor_even_the_presence_of_sensation :
    (∀ x, isRash x → ¬ isAfraid x) ∧
    (¬ isAfraid .blessed ∧ hasSensation .blessed ∧ ¬ isRash .blessed) ∧
    (¬ isAfraid .lifeless ∧ ¬ hasSensation .lifeless) ∧
    ¬ (∀ x, ¬ isAfraid x → isRash x) := by
  have peaceful : ¬ isAfraid .blessed := by simp [isAfraid]
  have composed : ¬ isRash .blessed := by simp [isRash]
  refine ⟨?_,⟨peaceful,by simp [hasSensation],composed⟩,
    ⟨by simp [isAfraid],by simp [hasSensation]⟩,fun all => composed (all .blessed peaceful)⟩
  intro x h
  change x = .rash at h
  subst x
  simp [isAfraid]

/-- The aim of securing a good is distinct from possessing present
security, so Augustine's language of precaution does not supply a
second positive movement away from the very same danger. -/
theorem taking_precautions_for_security_can_occur_while_security_is_still_absent
    {T : Type} (now later : T) (fears protects secure : T → Prop)
    (alarm : fears now) (precaution : ∀ t, fears t → protects t)
    (meaning : ∀ t, secure t ↔ ¬ fears t) (peace : ¬ fears later) :
    (protects now ∧ ¬ secure now) ∧ secure later ∧ now ≠ later := by
  have absent := fun h : secure now => (meaning now).1 h alarm
  exact ⟨⟨precaution now alarm,absent⟩,(meaning later).2 peace,fun eq => peace (eq ▸ alarm)⟩

end Aquinas.TheOppositesOfFear
