import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.MoralVirtueSpecies
import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.OrderOfVirtues

/-- I-II.55 pr. The distinction already established in q.54 makes
    goodness and badness grounds for separating habits by species. -/
theorem the_division_of_good_and_bad_habits_can_precede_the_study_of_their_causes {H S : Type}
    (good bad : H) (kind : H → S) (fitsReason : S → Prop)
    (fitting : fitsReason (kind good)) (opposed : ¬ fitsReason (kind bad)) :
    kind good ≠ kind bad ∧ good ≠ bad := by
  have kinds := Aquinas.MoralHabitDistinctions.virtue_and_vice_diverge_in_species kind fitsReason good bad fitting opposed
  exact ⟨kinds, fun e => kinds (congrArg kind e)⟩

/-- I-II.55 pr. The adjuncts of virtues include the fruits treated
    in q.70. Membership in the announced inquiry is wider than being
    a habit; the fruit can be a completed operation. -/
theorem the_announced_inquiry_into_virtue_and_its_adjuncts_includes_operations {A : Type}
    (a : A) (produced fitting delightful finalAct fruit habit studied : A → Prop)
    (operation : produced a ∧ fitting a ∧ finalAct a)
    (pleasure : ∀ x, fitting x → delightful x)
    (metaphor : ∀ x, produced x → finalAct x → delightful x → fruit x)
    (included : ∀ x, fruit x → studied x) (distinction : ∀ x, finalAct x → ¬ habit x) :
    studied a ∧ ¬ habit a ∧ ¬ (∀ x, studied x → habit x) := by
  have named := Aquinas.MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle
    produced fitting delightful finalAct fruit a operation pleasure metaphor
  have subject := included _ named
  have noHabit := distinction _ operation.2.2
  exact ⟨subject, noHabit, fun all => noHabit (all _ subject)⟩

/-- I-II.59 pr. Differentiation according to passions requires an
    account of their rational measure. Distinct passions can admit
    one virtue, as q.60.4 shows with fear and daring. -/
theorem distinguishing_virtues_about_passions_does_not_assign_one_virtue_to_each_distinct_passion
    {P M V : Type} (fear daring : P) (measure : P → M) (governs : M → V)
    (opposed : fear ≠ daring) (same : measure fear = measure daring) :
    ¬ (∀ a b, governs (measure a) = governs (measure b) → a = b) := by
  have witness := Aquinas.MoralVirtueSpecies.opposite_passions_can_share_one_virtue measure governs fear daring opposed same
  exact fun all => witness.1 (all _ _ witness.2)

/-- I-II.59 pr. Conversely, the sensitive kind of an affection does
    not determine which virtue governs its diverse objects. -/
theorem registering_a_passion_kind_without_its_relation_to_reason_does_not_specify_the_virtue
    {O P R V : Type} (x y : O) (passion : O → P) (rational : O → R) (virtue : O → V)
    (same : passion x = passion y) (different : rational x ≠ rational y)
    (specifies : ∀ a b, virtue a = virtue b → rational a = rational b) :
    ¬ ∃ assign : P → V, ∀ a, assign (passion a) = virtue a := by
  obtain ⟨one, distinct⟩ := Aquinas.MoralVirtueSpecies.one_kind_of_passion_can_fall_under_several_virtues
    passion rational virtue x y same different specifies
  intro h
  obtain ⟨assign, tracks⟩ := h
  exact distinct ((tracks x).symm.trans ((congrArg assign one).trans (tracks y)))

end Aquinas.OrderOfVirtues
