import Scholasticism.Aquinas.MoralOriginalDisorder
import Scholasticism.Aquinas.TheCounterfactualOfEveAndThePurityOfMary

namespace Aquinas.TheInfantsDispositionAndTheLossOfHarmony

/-- I-II.82.1, arg. 1. The objection combines Anselm’s account of injustice with the opposition between privation and possession. Its exclusion is indexed to the same perfection. -/
theorem anselms_account_of_injustice_as_the_absence_of_what_is_due_excludes_having_the_opposed_justice_in_the_same_respect
    {P : Type}
    (child : P)
    (owes possesses deprived : P → Prop)
    (definition : ∀ p, deprived p ↔ owes p ∧ ¬ possesses p)
    (inherited : deprived child) :
    (owes child ∧ ¬ possesses child) ∧ ¬ (∀ p, owes p → possesses p) := by
  have d := (definition _).mp inherited
  exact ⟨d,fun all => d.2 (all _ d.1)⟩

/-- I-II.82.1, ad 1. The matter for the analogy is a real disposition of bodily elements or powers. Loss of the former harmony does not remove those parts or leave them without any disposition. -/
theorem a_disease_can_be_privative_with_respect_to_health_and_positive_with_respect_to_the_arrangement_of_its_parts
    {D : Type}
    (body soul : D)
    (lacksHarmony hasDisorderedParts pureAbsence : D → Prop)
    (illness : lacksHarmony body ∧ hasDisorderedParts body)
    (disorder : lacksHarmony soul ∧ hasDisorderedParts soul)
    (pure : ∀ d, pureAbsence d → ¬ hasDisorderedParts d) :
    (¬ pureAbsence body ∧ ¬ pureAbsence soul) ∧ ¬ (∀ d, lacksHarmony d → pureAbsence d) := by
  have h := fun p => pure _ p illness.2
  have s := fun p => pure _ p disorder.2
  exact ⟨⟨h,s⟩,fun all => s (all _ disorder.1)⟩

/-- I-II.82.1, arg. 2. The objection uses the sleeping subject to deny that a retained habitual disposition of action is by itself an actual personal fault. -/
theorem the_sleeper_with_an_acquired_vice_supplies_a_counterexample_to_identifying_its_settled_possession_with_a_present_culpable_deed
    {P : Type}
    (sleeper : P)
    (hasVice elicits chargedWithAct : P → Prop)
    (retention : hasVice sleeper)
    (rest : ¬ elicits sleeper)
    (actual : ∀ p, chargedWithAct p → elicits p) :
    (hasVice sleeper ∧ ¬ chargedWithAct sleeper) ∧ ¬ (∀ p, hasVice p → chargedWithAct p) := by
  have n := fun h => rest (actual _ h)
  exact ⟨⟨retention,n⟩,fun all => n (all _ retention)⟩

/-- I-II.82.1, ad 2. Aquinas restricts the sleeper inference to the disorder of an act. The earlier explanation of the inherited condition supplies a distinct basis of attribution even in someone who has not elicited an act. -/
theorem liability_attributed_to_a_received_nature_has_a_different_condition_from_the_charge_for_a_new_act_by_its_recipient
    {P N : Type}
    (child : P)
    (nature : N)
    (receives : P → N → Prop)
    (deprived : N → Prop)
    (inherits elicits personallyActs : P → Prop)
    (origin : receives child nature)
    (loss : deprived nature)
    (propagation : ∀ p n, receives p n → deprived n → inherits p)
    (quiet : ¬ elicits child)
    (act : ∀ p, personallyActs p → elicits p) :
    (inherits child ∧ ¬ personallyActs child) ∧ ¬ (∀ p, inherits p → personallyActs p) := by
  have r := Aquinas.MoralOriginalTransmission.the_disorder_of_shared_nature_reaches_its_recipients receives deprived inherits child nature origin loss propagation
  have n := fun h => quiet (act _ h)
  exact ⟨⟨r,n⟩,fun all => n (all _ r)⟩

/-- I-II.82.1, arg. 3. The objection restricts evil operative habits to those acquired by an antecedent act, then observes that the child need not have performed such an act. -/
theorem the_absence_of_a_preceding_evil_act_by_the_child_excludes_an_acquired_bad_habit_on_the_objectors_rule
    {P : Type}
    (child : P)
    (precedingAct acquiredEvil confusedWithOrigin : P → Prop)
    (noAct : ¬ precedingAct child)
    (acquisition : ∀ p, acquiredEvil p → precedingAct p)
    (proposed : ∀ p, confusedWithOrigin p → acquiredEvil p) :
    ¬ acquiredEvil child ∧ ¬ confusedWithOrigin child := ⟨fun a => noAct (acquisition _ a),fun h => noAct (acquisition _ (proposed _ h))⟩

/-- I-II.82.1, ad 3. The act preceding the inherited disorder is attributed to the first parent. The later impulse follows through loss of a restraint, as bodily disorder can make irregular movement possible. -/
theorem a_weakened_restraint_can_explain_indirect_inclination_even_when_the_recipient_has_not_formed_a_habit_by_any_personal_act
    {S : Type}
    (child : S)
    (received lacksRestraint openToDisorder personalAct acquired : S → Prop)
    (origin : received child)
    (privation : ∀ p, received p → lacksRestraint p)
    (indirect : ∀ p, lacksRestraint p → openToDisorder p)
    (quiet : ¬ personalAct child)
    (acquisition : ∀ p, acquired p → personalAct p) :
    (openToDisorder child ∧ ¬ acquired child) ∧ ¬ (∀ p, openToDisorder p → acquired p) := by
  have h := indirect _ (privation _ origin)
  have n := fun a => quiet (acquisition _ a)
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- I-II.82.1, s. c.. Augustine says that the inclination is present at birth, that baptism releases its liability, and that a child who later reaches the age of a command can resist. Aquinas infers a habit in the broad sense from aptitude. -/
theorem the_infants_innate_inclination_and_possible_later_struggle_distinguish_a_disposition_from_a_present_act_in_augustines_account
    {S : Type}
    (infant later : S)
    (inclined acts canStruggle liable : S → Prop)
    (infancy : inclined infant ∧ ¬ acts infant)
    (persistence : inclined later)
    (release : ¬ liable later)
    (mature : canStruggle later) :
    (inclined infant ∧ ¬ acts infant) ∧ (inclined later ∧ canStruggle later ∧ ¬ liable later) ∧ ¬ (∀ s, inclined s → acts s) := ⟨infancy,⟨persistence,mature,release⟩,fun all => infancy.2 (all _ infancy.1)⟩

/-- I-II.82.1, co.. The determination takes the second sense of habit from the way the parts of a nature are disposed. It excludes direct operative determination appropriate to an acquired skill or virtue. -/
theorem the_disposition_of_a_composite_nature_can_be_a_habit_in_the_sense_of_health_or_illness_without_being_a_science_or_an_acquired_virtue
    {D : Type}
    (disorder : D)
    (lost settled broad directlyOrders operative : D → Prop)
    (disharmony : lost disorder)
    (stability : ∀ d, lost d → settled d)
    (definition : ∀ d, settled d → broad d)
    (indirect : ¬ directlyOrders disorder)
    (operativeRule : ∀ d, operative d → directlyOrders d) :
    (broad disorder ∧ ¬ operative disorder) ∧ ¬ (∀ d, broad d → operative d) := by
  have b := Aquinas.MoralOriginalDisorder.lost_harmony_constitutes_a_disposition_in_the_broad_sense lost settled broad disorder disharmony stability definition
  have n := fun op => indirect (operativeRule _ op)
  exact ⟨⟨b,n⟩,fun all => n (all _ b)⟩

end Aquinas.TheInfantsDispositionAndTheLossOfHarmony
