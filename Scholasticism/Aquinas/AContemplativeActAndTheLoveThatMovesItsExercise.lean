import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.PrecedenceOfTheTwoLives
import Scholasticism.Aquinas.TheGrammariansErrorAndTheBelieversAssent

namespace Aquinas.AContemplativeActAndTheLoveThatMovesItsExercise

/-- Contemplation is an internal operation. A lack of outward production
rebuts an attribution of craft, yet leaves an immanent good exercise available. -/
theorem an_actual_consideration_of_truth_can_be_an_operation_without_an_exterior_product
    {A : Type} (inner outer : A → Prop) (inquiry : A) (consideration : inner inquiry)
    (withoutProduct : ¬ outer inquiry) :
    (inner inquiry ∨ outer inquiry) ∧ ¬ (∀ a, (inner a ∨ outer a) → outer a) :=
  ⟨Or.inl consideration,fun collapse => withoutProduct (collapse inquiry (Or.inl consideration))⟩

/-- The same acquired science can be retained across an idle and an active
occasion. Its presence can confer the capacity on both. -/
theorem retaining_science_on_two_occasions_does_not_guarantee_its_actual_exercise_on_both
    {T : Type} (knows capable wills considers : T → Prop) (idle active : T)
    (both : knows idle ∧ knows active) (capacity : ∀ t, knows t → capable t)
    (use : ∀ t, considers t → wills t) (rest : ¬ wills idle) (engaged : considers active) :
    (capable idle ∧ ¬ considers idle) ∧ (capable active ∧ wills active) ∧
    idle ≠ active ∧ ¬ (∀ t, capable t → considers t) := by
  obtain ⟨can,unused⟩ := MoralIntellectualVirtues.speculative_virtue_supplies_capacity_for_truth
    knows capable wills considers idle both.1 capacity use rest
  exact ⟨⟨can,unused⟩,⟨capacity active both.2,use active engaged⟩,
    fun eq => unused (eq ▸ engaged),fun all => unused (all idle can)⟩

/-- The object contemplated and the contemplation exercised have different
relations to happiness. A person can act from charity in knowing a natural
object. The merit of that exercise need not make the object complete beatitude. -/
theorem charity_can_order_contemplation_of_a_natural_object_without_making_that_object_beatitude
    {A O : Type} (objectOf : A → O) (fromLove merit genuineBeginning : A → Prop)
    (act : A) (nature God : O) (different : nature ≠ God) (considers : objectOf act = nature)
    (love : fromLove act) (root : ∀ a, fromLove a → merit a)
    (likeness : genuineBeginning act) :
    (merit act ∧ genuineBeginning act) ∧ objectOf act ≠ God ∧
    ¬ (∀ a, merit a → objectOf a = God) := by
  have other : objectOf act ≠ God := fun eq => different (considers.symm.trans eq)
  exact ⟨⟨root act love,likeness⟩,other,fun all => other (all act (root act love))⟩

/-- In Gregory's comparison of the lives, ordering the kinds does not
give a universal ordering of individuals independently of actual charity. -/
theorem gregorys_comparison_allows_a_minister_to_exercise_greater_charity_than_a_contemplative
    {P K : Type} (kind : P → K) (higher : K → K → Prop) (love merit : P → P → Prop)
    (minister thinker : P) (rank : higher (kind thinker) (kind minister))
    (service : love minister thinker) (root : ∀ p q, love p q → merit p q)
    (asymmetric : ∀ p q, merit p q → ¬ merit q p) :
    (higher (kind thinker) (kind minister) ∧ merit minister thinker) ∧
    ¬ (∀ p q, higher (kind p) (kind q) → merit p q) := by
  have result := PrecedenceOfTheTwoLives.comparison_by_kind_does_not_determine_each_individuals_merit
    kind higher love merit minister thinker rank service root
  exact ⟨result,fun all => asymmetric _ _ result.2 (all thinker minister rank)⟩

/-- Aristotle's logical separation of science and virtue under the
appetitive criterion is consistent with a science being good as a capacity
for truth. The limited predication does not make every knower morally good. -/
theorem calling_science_a_virtue_for_truth_is_consistent_with_excluding_it_under_the_appetitive_criterion
    {P : Type} (knows reaches goodExercise goodAgent : P → Prop) (badScholar : P)
    (truth : ∀ p, knows p → reaches p) (endRule : ∀ p, reaches p → goodExercise p)
    (science : knows badScholar) (bad : ¬ goodAgent badScholar) :
    (∀ p, knows p → goodExercise p) ∧ ¬ (∀ p, knows p → goodAgent p) ∧
    ¬ (∀ p, goodExercise p → goodAgent p) := by
  obtain ⟨proper,_,limited⟩ := TheGrammariansErrorAndTheBelieversAssent.truth_can_be_the_good_of_intellect_without_making_every_knower_a_good_person
    knows reaches goodExercise goodAgent badScholar truth endRule science bad
  exact ⟨proper,fun all => bad (all badScholar science),limited⟩

/-- The counterauthority provides at least one excellent disposition for
knowing necessary objects. The restriction to speculative habits yields
an existential conclusion and does not classify every apparent opinion. -/
theorem an_intellectual_virtue_for_necessary_truth_supplies_a_speculative_instance
    {H : Type} (virtue necessary speculative : H → Prop)
    (instance_ : ∃ h, virtue h ∧ necessary h) (field : ∀ h, necessary h → speculative h) :
    ∃ h, speculative h ∧ virtue h := by
  obtain ⟨h,v,n⟩ := instance_
  exact ⟨h,field h n,v⟩

end Aquinas.AContemplativeActAndTheLoveThatMovesItsExercise
