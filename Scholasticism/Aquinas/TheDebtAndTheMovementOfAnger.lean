import Scholasticism.Aquinas.MoralVirtueSpecies
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.TheDebtAndTheMovementOfAnger

/-- The first objection reads productive of an action as primarily concerned
with actions. Distinguish the two relations by their extensions. -/
theorem a_good_action_can_be_an_effect_of_a_virtue_whose_proper_matter_is_a_passion
    {V A : Type} (produces : V → A → Prop) (good : A → Prop) (aboutAction aboutPassion : V → Prop)
    (v : V) (exercise : A) (work : produces v exercise) (right : good exercise)
    (matter : aboutPassion v) (distinct : ∀ w, aboutPassion w → ¬ aboutAction w) :
    (∃ a, produces v a ∧ good a) ∧ aboutPassion v ∧
      ¬ (∀ w, (∃ a, produces w a ∧ good a) → aboutAction w) := by
  have effect : ∃ a, produces v a ∧ good a := ⟨exercise,work,right⟩
  exact ⟨effect,matter,fun uniform => distinct v matter (uniform v effect)⟩

/-- Keep a sale and its due fixed in two states. The accompanying affection
can differ, although in each state it attends that very transaction. -/
theorem affection_in_each_sale_does_not_make_its_due_determine_the_sellers_feeling
    {S G F : Type} (due : S → G) (feeling : S → F) (accompanies : S → F → Prop)
    (first second : S) (attendance : ∀ s, accompanies s (feeling s))
    (debt : due first = due second) (variation : feeling first ≠ feeling second) :
    (accompanies first (feeling first) ∧ accompanies second (feeling second)) ∧
    ¬ (∀ x y, due x = due y → feeling x = feeling y) :=
  ⟨⟨attendance first,attendance second⟩,
    JusticeAsVirtue.an_inward_passion_need_not_alter_an_external_due due feeling first second debt variation⟩

/-- In one particular deed both measures can be broken. An independently
witnessed instance of anger without an unjust deed rules out identifying the
two criteria merely because they concur in the first instance. -/
theorem the_unjust_blow_and_the_excess_of_anger_are_distinct_failures_in_one_deed
    {A : Type} (wrong anger unjust immoderate : A → Prop) (blow restraint : A)
    (violated : wrong blow) (motive : anger blow)
    (justice : ∀ a, wrong a → unjust a) (meekness : ∀ a, anger a → immoderate a)
    (restrained : anger restraint ∧ ¬ unjust restraint) :
    (unjust blow ∧ immoderate blow) ∧ ¬ (∀ a, immoderate a → unjust a) := by
  have both := MoralVirtueSpecies.external_due_and_interior_measure_can_both_fail
    wrong anger unjust immoderate blow violated motive justice meekness
  exact ⟨both,fun collapse => restrained.2 (collapse restraint (meekness restraint restrained.1))⟩

/-- In the special case of a quantified debt in like units, the amount due
gives an external measure. A disliked payment can meet it, and pleasure in
paying cannot repair a shortfall. -/
theorem exact_payment_and_underpayment_are_measured_even_when_the_payers_feelings_are_reversed
    (due paid short : Nat) (pleased : Nat → Prop) (equal : paid = due) (less : short < due)
    (reluctant : ¬ pleased paid) (delighted : pleased short) :
    (JusticeAndRight.MeetsDue due paid ∧ ¬ pleased paid) ∧
    (¬ JusticeAndRight.MeetsDue due short ∧ pleased short) := by
  have paidTest := JusticeAsVirtue.the_external_mean_is_neither_excess_nor_defect due paid
  have shortTest := JusticeAsVirtue.the_external_mean_is_neither_excess_nor_defect due short
  exact ⟨⟨paidTest.mpr (by omega),reluctant⟩,⟨fun h => (shortTest.mp h).1 less,delighted⟩⟩

/-- A motive can make a good difference to the act. The same outward
performance can also occur with another motive. The implication from an
ordered passion to an ordered deed does not identify the two predicates. -/
theorem an_ordered_affection_can_issue_in_a_due_act_also_performed_from_another_motive
    {S : Type} (motiveRight deedRight : S → Prop) (first second : S)
    (moves : ∀ x, motiveRight x → deedRight x)
    (wellDisposed : motiveRight first) (other : deedRight second ∧ ¬ motiveRight second) :
    (motiveRight first ∧ deedRight first) ∧ (deedRight second ∧ ¬ motiveRight second) ∧
    ¬ (∀ x, deedRight x ↔ motiveRight x) :=
  ⟨⟨wellDisposed,moves first wellDisposed⟩,other,fun all => other.2 ((all second).mp other.1)⟩

end Aquinas.TheDebtAndTheMovementOfAnger
