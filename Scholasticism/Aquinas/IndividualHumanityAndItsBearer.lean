import Scholasticism.Aquinas.AssumableNature
import Scholasticism.Lombard.Incarnation

namespace Aquinas.IndividualHumanityAndItsBearer

/-- III.4.2 arg. 1 and ad 1. Individuation singles out a bearer. Boethius's
definition applies to the subsisting rational individual. If the one bearer
is the Word, it supplies no second individual to serve as the prior object. -/
theorem individuating_the_assumed_humanity_cannot_supply_a_second_bearer
    {Nature Subject : Type} (humanity : Nature) (word : Subject)
    (bears : Subject → Nature → Prop) (rational person : Subject → Prop)
    (inWord : bears word humanity) (onlyBearer : ∀ s, bears s humanity → s = word)
    (rationalWord : rational word) (boethius : ∀ s, rational s → person s) :
    (∃ s, bears s humanity ∧ person s) ∧ ¬ ∃ s, bears s humanity ∧ s ≠ word := by
  exact ⟨⟨word, inWord, boethius word rationalWord⟩, fun ⟨s, has, apart⟩ => apart (onlyBearer s has)⟩

/-- III.4.2 arg. 2 and ad 2. The same inventory of natural perfections can
be complete with or without union. Separate personality ordinarily accompanies
the complete nature, but this does not make it one of the perfections in that inventory. -/
theorem unchanged_natural_perfections_can_accompany_different_modes_of_subsistence :
    ∃ (essential : Bool → Prop) (possesses : Bool → Bool → Prop) (ownPerson : Bool → Prop),
      (∀ union feature, essential feature → possesses union feature) ∧
      (∀ feature, possesses false feature ↔ possesses true feature) ∧
      ownPerson false ∧ ¬ ownPerson true ∧
      ¬ (∀ union, (∀ feature, essential feature → possesses union feature) → ownPerson union) := by
  let essential : Bool → Prop := fun feature => feature = true
  let holds : Bool → Bool → Prop := fun _ feature => essential feature
  let own : Bool → Prop := fun union => union = false
  have complete : ∀ u f, essential f → holds u f := fun _ _ h => h
  have noOwn : ¬ own true := Bool.noConfusion
  exact ⟨essential, holds, own, complete, fun _ => Iff.rfl, rfl, noOwn,
    fun necessary => noOwn (necessary true (complete true))⟩

/-- III.4.2 s.c. and co. Fulgentius gives the type of the received object.
Lombard supplies the simultaneity reading, which gives a distinct argument
against a personal object already subsisting before the union. -/
theorem assuming_flesh_and_soul_together_leaves_no_prior_personal_object
    {Subject : Type} (prior subsistedApart : Subject → Prop) (takesFlesh takesSoul : Prop)
    (flesh : takesFlesh) (soul : takesSoul) (priority : ∀ s, prior s → subsistedApart s)
    (unitedFromOrigin : ∀ s, ¬ subsistedApart s) :
    (takesFlesh ∧ takesSoul) ∧ ¬ ∃ s, prior s :=
  Lombard.assumption_excludes_an_antecedent_independent_person prior subsistedApart
    (takesFlesh ∧ takesSoul) ⟨flesh, soul⟩ priority unitedFromOrigin

/-- III.4.3 arg. 1–2, co. and replies. Both reasons Aquinas gives for
allowing Augustine's locution hold even though its literal personal reading
fails. The nature is taken and its bearer is a man as the term of the union. -/
theorem the_two_grounds_for_the_patristic_locution_leave_its_strict_reading_false
    {Nature Subject : Type} (humanity : Nature) (word : Subject) (has takes : Subject → Nature → Prop)
    (man antecedent term : Subject → Prop) (assumption : takes word humanity)
    (vesting : ∀ s n, takes s n → has s n) (denotes : ∀ s, has s humanity → man s)
    (oneTerm : term word) (priority : ∀ s, antecedent s → ¬ term s) :
    (takes word humanity ∧ man word) ∧ ¬ antecedent word := by
  have result := Aquinas.AssumableNature.concrete_predication_and_the_object_of_assumption
    humanity word has takes man antecedent assumption vesting denotes term oneTerm priority
  exact ⟨⟨assumption, result.1⟩, result.2⟩

/-- III.4.3 co. and s.c. On the hypothesis of a second subject, the strict
locution has a possible referent. Requiring one hypostasis removes precisely
that interpretation. The two cases compare theories, not successive times. -/
theorem a_strict_assumed_man_depends_on_the_hypothesis_of_another_subject :
    ∃ bearer : Bool → Bool → Prop,
      (∀ s, bearer false s → s = false) ∧ ¬ (∃ s, bearer false s ∧ s ≠ false) ∧
      (bearer true false ∧ ∃ s, bearer true s ∧ s ≠ false) := by
  let bearer : Bool → Bool → Prop := fun two s => s = false ∨ two = true
  have unique : ∀ s, bearer false s → s = false := fun _ h => h.resolve_right Bool.noConfusion
  exact ⟨bearer, unique, fun ⟨s, h, apart⟩ => apart (unique s h),
    Or.inl rfl, true, Or.inr rfl, Bool.noConfusion⟩

/-- III.4.3 arg. 3 and ad 3. Instantiating humanity in the Word and in
Peter does not exchange their individual natures. Assuming the humanity
which is the Word's makes the Word human without making him Peter. -/
theorem predicating_man_of_the_word_does_not_identify_him_with_peter :
    ∃ (human : Bool → Prop) (natureOf : Bool → Bool) (taken : Bool → Prop),
      human false ∧ human true ∧ taken (natureOf false) ∧ ¬ taken (natureOf true) ∧
      natureOf false ≠ natureOf true ∧ ¬ (∀ s t, human s → human t → s = t) := by
  refine ⟨fun _ => True, id, fun n => n = false, trivial, trivial, rfl, Bool.noConfusion,
    Bool.noConfusion, ?_⟩
  intro same
  exact Bool.noConfusion (same false true trivial trivial)

end Aquinas.IndividualHumanityAndItsBearer
