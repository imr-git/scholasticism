import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.IntellectPassionAndSelfMotion

namespace Aquinas.TheCharioteerAndTheGovernmentOfAppetite

/-- The same sensory operation can occur in a human and in another animal.
Whether the appetite can participate in reason is a further condition. -/
theorem sharing_a_sensory_power_does_not_settle_its_capacity_to_participate_in_reason
    {P : Type} (senses responsive : P → Prop) (human animal : P)
    (common : senses human ∧ senses animal) (participates : responsive human)
    (without : ¬ responsive animal) :
    (senses human ∧ responsive human) ∧ human ≠ animal ∧
    ¬ (∀ p, senses p → ¬ responsive p) ∧ ¬ (∀ p, senses p → responsive p) :=
  ⟨⟨common.1,participates⟩,fun eq => without (eq ▸ participates),
   fun h => h human common.1 participates,fun h => without (h animal common.2)⟩

/-- Paul can deny that the flesh supplies goodness of itself and call on
believers to offer bodily members in the service of justice. The inference
from instrumental service to goodness originating in the instrument fails. -/
theorem a_bodily_member_can_serve_justice_without_being_the_source_of_its_goodness
    {M : Type} (offered serving goodOfItself : M → Prop) (member_ : M)
    (oblation : offered member_) (use : ∀ m, offered m → serving m)
    (lack : ¬ goodOfItself member_) :
    serving member_ ∧ ¬ (∀ m, serving m → goodOfItself m) :=
  ⟨use _ oblation,fun all => lack (all _ (use _ oblation))⟩

/-- The artisan and tool illustration yields a necessary condition on each.
Its contrapositive isolates the obstruction on either side. -/
theorem an_ill_disposed_instrument_can_prevent_a_perfect_act_even_under_a_well_disposed_director
    {A P : Type} (perfect : A → Prop) (directs serves : P → A → Prop)
    (disposed : P → Prop) (a : A) (reason appetite : P)
    (guide : directs reason a) (instrument : serves appetite a)
    (agent : ∀ x p, perfect x → directs p x → disposed p)
    (tool : ∀ x p, perfect x → serves p x → disposed p) :
    (perfect a → disposed reason ∧ disposed appetite) ∧
    ((disposed reason ∧ ¬ disposed appetite) → ¬ perfect a) ∧
    (¬ disposed reason → ¬ perfect a) := by
  have joint := fun (h : perfect a) =>
    MoralVirtueSubjects.sensitive_power_must_share_in_rational_order
      perfect directs serves disposed a reason appetite h guide instrument agent tool
  exact ⟨joint,fun h result => h.2 (joint result).2,fun h result => h (joint result).1⟩

/-- The bodily comparison is restricted to movements naturally subject
to command. If emotional appetite resists on one commanded occasion, the
extension of that comparison to appetite's every movement is false. -/
theorem an_appetite_that_can_resist_and_also_obey_needs_a_different_kind_of_government
    {T : Type} (opposed obedient : T) (commands follows resists influences bodily : T → Prop)
    (both : commands opposed ∧ commands obedient) (obeys : follows obedient)
    (against : resists opposed) (opposition : ∀ t, resists t → ¬ follows t)
    (pressure : influences opposed) (naturalMovement : ∀ t, commands t → bodily t) :
    (bodily opposed ∧ ¬ follows opposed) ∧ (bodily obedient ∧ follows obedient) ∧
    opposed ≠ obedient ∧ ¬ (∀ t, commands t → follows t) := by
  have result := IntellectPassionAndSelfMotion.political_rule_allows_a_contrary_movement_in_what_is_governed
    opposed obedient commands follows resists influences both obeys against opposition pressure
  exact ⟨⟨naturalMovement _ both.1,opposition _ against⟩,⟨naturalMovement _ both.2,obeys⟩,result.2.2⟩

inductive Seat where | irascible | concupiscible | reason deriving DecidableEq
inductive Habit where | courage | temperance | prudence deriving DecidableEq

def seat : Habit → Seat | .courage => .irascible | .temperance => .concupiscible | .prudence => .reason

/-- The counterauthority supplies two different sensitive seats. Prudence's
contribution to a choice does not place the two dispositions to passion in reason. -/
theorem courage_and_temperance_can_contribute_to_choice_from_seats_distinct_from_prudence :
    seat .courage = .irascible ∧ seat .temperance = .concupiscible ∧
    seat .courage ≠ seat .prudence ∧ seat .temperance ≠ seat .prudence ∧
    (∀ x, seat x = seat .prudence → x = .prudence) := by
  exact ⟨rfl,rfl,by decide,by decide,fun x => by cases x <;> decide⟩

/-- One chooser can intend the right end but select an unsuitable means.
Successful moral choice regarding passion needs both the affective direction
toward the end and the practical judgment concerning the means. -/
theorem directing_passion_toward_the_right_end_leaves_the_selection_of_a_suitable_means_open :
    let soundChoice := fun endRight meansRight : Bool => endRight = true ∧ meansRight = true
    soundChoice true true ∧ ¬ soundChoice true false ∧ ¬ soundChoice false true ∧
    (∀ e m, soundChoice e m → e = true ∧ m = true) := by
  exact ⟨⟨rfl,rfl⟩,fun h => (by decide : false ≠ true) h.2,fun h => (by decide : false ≠ true) h.1,fun _ _ h => h⟩

end Aquinas.TheCharioteerAndTheGovernmentOfAppetite
