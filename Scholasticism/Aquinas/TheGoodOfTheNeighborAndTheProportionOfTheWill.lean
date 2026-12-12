import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.MoralTheologicalVirtues
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.TheGoodOfTheNeighborAndTheProportionOfTheWill

/-- The will has its own proportionate rational good. A single willing
subject can face goods on both sides of that limit. The contrast refutes
the first objection's unrestricted appeal to natural sufficiency. -/
theorem natural_sufficiency_for_a_proportionate_good_does_not_cover_every_good_one_must_will
    {P G : Type} (native needs : P → G → Prop) (person : P) (own other : G)
    (proportionate : native person own) (beyond : ¬ native person other)
    (adequate : ∀ p g, ¬ needs p g → native p g) (sufficesHere : ¬ needs person own) :
    own ≠ other ∧ (¬ needs person own ∧ needs person other) ∧ ¬ (∀ g, ¬ needs person g) := by
  have need := MoralVirtueSubjects.will_needs_virtue_for_goods_beyond_its_proportion
    native needs other person beyond adequate
  exact ⟨fun eq => beyond (eq ▸ proportionate),⟨sufficesHere,need⟩,fun all => all other need⟩

/-- The supernatural case presupposes an actual gift ordering the person
to beatitude and the limit of natural principles. Given these distinct
premises, the directing principle exceeds the natural order. -/
theorem the_gift_directing_a_person_to_divine_beatitude_exceeds_a_merely_natural_principle
    {P G : Type} (natural : P → Prop) (directs : P → G → Prop) (withinNature : G → Prop)
    (beatitude : G) (above : ¬ withinNature beatitude)
    (proportion : ∀ p g, natural p → directs p g → withinNature g)
    (gift : ∃ p, directs p beatitude) :
    (∃ p, directs p beatitude ∧ ¬ natural p) ∧ ¬ (∀ p, directs p beatitude → natural p) := by
  obtain ⟨p,d,n⟩ := MoralTheologicalVirtues.supernatural_end_requires_a_superadded_principle
    natural directs withinNature beatitude above proportion gift
  exact ⟨⟨p,d,n⟩,fun all => n (all p d)⟩

/-- What the neighbor is owed is a relation. The same sensible transfer
can discharge an obligation or be an unsolicited gift. Grasping the due
under that aspect requires an appetite informed by reason. -/
theorem the_debt_considered_as_owed_to_another_exceeds_the_range_of_merely_sensible_appetite
    {P O : Type} (reaches : P → O → Prop) (sensible : O → Prop) (sense will : P)
    (debt : O) (scope : ∀ o, reaches sense o → sensible o) (relational : ¬ sensible debt)
    (canWill : reaches will debt) :
    reaches will debt ∧ ¬ reaches sense debt ∧ will ≠ sense := by
  have excluded := JusticeAsVirtue.a_relational_object_requires_the_appetite_informed_by_reason
    reaches sensible sense debt scope relational
  exact ⟨canWill,excluded,fun eq => excluded (eq ▸ canWill)⟩

inductive Deed where | moderateFear | renderDue | loveGod deriving DecidableEq
inductive Subject where | senseAppetite | will deriving DecidableEq
def specialSeat : Deed → Subject | .moderateFear => .senseAppetite | .renderDue | .loveGod => .will

/-- Three voluntary acts suffice to disprove the proposed transfer from
being voluntary to needing a special habitual perfection of will for each. -/
theorem every_deed_in_the_example_is_voluntary_although_only_some_call_for_a_special_virtue_in_will :
    let voluntary := fun _ : Deed => True
    (∀ d, voluntary d) ∧ specialSeat .moderateFear ≠ .will ∧
    specialSeat .renderDue = .will ∧ specialSeat .loveGod = .will ∧
    ¬ (∀ d, voluntary d → specialSeat d = .will) := by
  exact ⟨fun _ => trivial,by decide,rfl,rfl,fun h => (by decide : specialSeat .moderateFear ≠ .will) (h .moderateFear trivial)⟩

inductive Virtue where | justice | charity | courage deriving DecidableEq
def inWill : Virtue → Bool | .justice | .charity => true | .courage => false
def theological : Virtue → Bool | .charity => true | _ => false
def moral : Virtue → Bool | .justice | .courage => true | .charity => false

/-- Both justice and charity inhere in will. The reply preserves the
theological exception to the inference from appetitive seat to moral type. -/
theorem sharing_will_as_subject_does_not_erase_the_theological_exception_to_moral_classification :
    inWill .justice = true ∧ inWill .charity = true ∧
    (∀ v, inWill v = true → theological v = false → moral v = true) ∧
    ¬ (∀ v, inWill v = true → moral v = true) := by
  exact ⟨rfl,rfl,fun v => by cases v <;> decide,fun all =>
    (by decide : moral .charity ≠ true) (all .charity rfl)⟩

/-- The counterauthority compares a mover with what it moves. The lesser
perfection supplies a lower bound on the greater. This comparison alone
cannot determine the specific object for which will needs the perfection. -/
theorem the_perfection_required_in_the_moved_power_gives_a_lower_bound_in_its_mover
    (moved mover needed : Nat) (order : moved < mover) (requires : needed ≤ moved) :
    needed < mover ∧ ¬ (mover ≤ moved) :=
  ⟨Nat.lt_of_le_of_lt requires order,Nat.not_le_of_lt order⟩

end Aquinas.TheGoodOfTheNeighborAndTheProportionOfTheWill
