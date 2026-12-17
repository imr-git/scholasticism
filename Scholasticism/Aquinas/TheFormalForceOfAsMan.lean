import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.TheFormalForceOfAsMan

open Aquinas.ConcretePredication

/-- III.16.10 arg. 1 and ad 1. Creature can be said of the abstract
human nature and of its concrete bearer under that nature, while the
bearer is not identical with the humanity he has. -/
theorem predication_under_an_assumed_nature_does_not_require_identity_with_it
    {Being : Type} (christ humanity : Being) (has : Being → Being → Prop)
    (created : Being → Prop) (asTo : Being → Being → Prop)
    (assumed : has christ humanity) (made : created humanity) (distinct : christ ≠ humanity)
    (formal : ∀ b n, has b n → created n → asTo b n) :
    (created humanity ∧ asTo christ humanity) ∧
    ¬ (∀ b n, asTo b n → b = n) :=
  ⟨⟨made, formal christ humanity assumed made⟩,
    fun all => distinct (all christ humanity (formal christ humanity assumed made))⟩

/-- III.16.10 arg. 2, co., ad 2. Replacing a reduplicative formula with
an unqualified concrete subject need not preserve its truth. A subject
use can pick out the uncreated bearer while the repeated term picks out
the created nature. -/
theorem a_formally_true_reduplication_can_fail_when_the_term_is_used_to_designate_the_bearer
    {Nature Bearer : Type} (human : Nature) (son : Bearer)
    (createdNature : Nature → Prop) (createdBearer : Bearer → Prop)
    (assumed : createdNature human) (eternal : ¬ createdBearer son) :
    ∃ reads : Respect → Prop, (reads .nature ↔ createdNature human) ∧
      (reads .person ↔ createdBearer son) ∧ ¬ (reads .nature → reads .person) := by
  obtain ⟨reads, formal, personal, fn, ps⟩ :=
    created_as_to_humanity_and_uncreated_as_to_person human son createdNature createdBearer assumed eternal
  exact ⟨reads, fn, ps, fun transfer => personal (transfer formal)⟩

/-- III.16.10 arg. 3, ad 3. If all the natures of a bearer are just its
human nature, a predicate of that nature extends to every nature of the
bearer. With a second, uncreated nature the inference no longer holds. -/
theorem the_rule_for_a_bearer_with_only_human_nature_has_a_two_nature_counterexample
    {Bearer Nature : Type} (ordinary son : Bearer) (human divine : Nature)
    (has : Bearer → Nature → Prop) (created : Nature → Prop)
    (ordinaryHuman : has ordinary human) (oneNature : ∀ n, has ordinary n → n = human)
    (assumed : has son human)
    (divinity : has son divine) (made : created human) (unmade : ¬ created divine) :
    (has ordinary human ∧ ∀ n, has ordinary n → created n) ∧ (has son human ∧ created human) ∧
    ¬ (∀ n, has son n → created n) :=
  ⟨⟨ordinaryHuman, fun n h => oneNature n h ▸ made⟩, ⟨assumed, made⟩, fun all => unmade (all divine divinity)⟩

/-- III.16.10 s.c. The creator–creature division yields the stated
conclusion at the stipulated respect. It is invalid to carry the denial
of Creator at the human respect over to deity. -/
theorem exclusion_of_creator_at_the_human_respect_decides_only_that_respect
    {Respect : Type} (human divine : Respect) (creator creature : Respect → Prop)
    (division : ∀ r, creator r ∨ creature r) (humanity : ¬ creator human) (deity : creator divine) :
    creature human ∧ ¬ (∀ r, ¬ creator r) :=
  ⟨(division human).resolve_left humanity, fun all => all divine deity⟩

end Aquinas.TheFormalForceOfAsMan
