import Scholasticism.Aquinas.PerfectionAndParticipation

namespace Aquinas.BeingAndGoodness

/-- I.5.1 co. Coextension of predicates alone cannot identify two
    grounds. This finite interpretation describes the logical gap that
    the metaphysical account of one and the same actuality must fill. -/
theorem coextensive_predicates_alone_do_not_identify_their_explanatory_grounds :
    ∃ (being good : Unit → Prop) (groundOfBeing groundOfGood : Unit → Bool),
      (∀ x, being x ↔ good x) ∧ groundOfBeing () ≠ groundOfGood () :=
  ⟨fun _ => True, fun _ => True, fun _ => true, fun _ => false, fun _ => Iff.rfl, Bool.noConfusion⟩

/-- I.5.1 co. Being and goodness can name the same actuality through
    different accounts. The real identity in this reconstruction comes
    from identifying both grounds with the very same act, while the
    previous theorem in the volume supplies extensional convertibility. -/
theorem one_actuality_can_ground_both_being_and_goodness_under_different_accounts {E F : Type}
    (being actual perfect desirable good : E → Prop) (act groundOfBeing groundOfGood : E → F)
    (asBeing : ∀ x, being x ↔ actual x) (asPerfect : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ desirable x) (account : ∀ x, desirable x ↔ good x)
    (first : ∀ x, being x → groundOfBeing x = act x)
    (last : ∀ x, good x → groundOfGood x = act x) :
    ∀ x, (being x ↔ good x) ∧ (being x → groundOfBeing x = groundOfGood x) := by
  have extension := Aquinas.Prima.convertibility_of_good_and_being E being actual perfect desirable good
    asBeing asPerfect appetite account
  intro x
  exact ⟨extension x, fun h => (first x h).trans (last x ((extension x).mp h)).symm⟩

/-- I.5.1 s.c. Augustine predicates good precisely insofar as we are.
    The cited authority supplies one direction. The converse follows in
    Aquinas's argument through desirability, perfection and actuality. -/
theorem augustines_qualified_testimony_supplies_one_direction_of_convertibility {E : Type}
    (being good perfect actual : E → Prop) (augustine : ∀ x, being x → good x)
    (appetite : ∀ x, good x → perfect x) (perfection : ∀ x, perfect x → actual x)
    (is : ∀ x, actual x → being x) : ∀ x, being x ↔ good x :=
  fun x => ⟨augustine x, fun h => is x (perfection x (appetite x h))⟩

/-- I.5.1 arg. 1 and ad 1. An existing substance awaiting a perfection
    due to it is already a being without qualification and good in one
    respect. It lacks goodness without qualification in the final sense. -/
theorem a_substance_can_exist_without_qualification_while_still_awaiting_its_final_good {E F : Type}
    (x : E) (substantialAct beingSimply : E → Prop) (due has : E → F → Prop)
    (goodInARespect goodSimply : E → Prop) (present : substantialAct x)
    (substance : ∀ y, substantialAct y → beingSimply y)
    (initialGood : ∀ y, substantialAct y → goodInARespect y)
    (completion : ∀ y, goodSimply y → ∀ f, due y f → has y f)
    (lacks : ∃ f, due x f ∧ ¬ has x f) :
    beingSimply x ∧ goodInARespect x ∧ ¬ goodSimply x := by
  obtain ⟨f, required, missing⟩ := lacks
  exact ⟨substance x present, initialGood x present, fun complete => missing (completion x complete f required)⟩

/-- I.5.1 arg. 2 and ad 2. Information through a further act can
    complete a bearer already in substantial act. The acquired
    determination has no need to give that bearer its first existence. -/
theorem a_final_determination_can_perfect_an_already_existing_bearer {T : Type}
    (early late : T) (existsAt complete : T → Prop) (substance : existsAt early ∧ existsAt late)
    (addition : ¬ complete early ∧ complete late) :
    early ≠ late ∧ existsAt early ∧ complete late ∧ ¬ (∀ t, existsAt t → complete t) :=
  ⟨fun eq => addition.1 (eq ▸ addition.2), substance.1, addition.2, fun all => addition.1 (all early substance.1)⟩

/-- I.5.1 arg. 3 and ad 3. Distinct degrees of science or virtue
    distinguish the acquired perfections of two already existent
    subjects. Such a comparison does not order their substantial existence. -/
theorem increasing_grades_of_knowledge_need_not_order_substantial_being {E : Type}
    (a b : E) (substantial : E → Prop) (knowledge : E → Nat) (both : substantial a ∧ substantial b)
    (more : knowledge a < knowledge b) :
    (substantial a ↔ substantial b) ∧ knowledge a ≠ knowledge b ∧
      ¬ (∀ x y, (substantial x ↔ substantial y) → knowledge x = knowledge y) := by
  have equiv : substantial a ↔ substantial b := ⟨fun _ => both.2, fun _ => both.1⟩
  exact ⟨equiv, Nat.ne_of_lt more, fun all => Nat.ne_of_lt more (all a b equiv)⟩

end Aquinas.BeingAndGoodness
