import Scholasticism.Aquinas.PresenceAndRectitude

namespace Aquinas.SightMemoryAndTheCrownPromisedToMany

/-- I–II.4.3 arg. 1. Augustine’s Sermon 117 distinguishes a sequence retained by memory from one ocular presentation of everything seen. -/
theorem seeing_each_side_in_succession_does_not_give_one_view_of_both
    {T Side : Type} (early late : T) (face back : Side) (sees remembers : T → Side → Prop)
    (firstLook : sees early face) (secondLook : sees late back)
    (retention : remembers late face) (exclusive : ∀ t, sees t face → ¬ sees t back) :
    early ≠ late ∧ (∃ t, sees t face) ∧ (∃ t, sees t back) ∧
      (remembers late face ∧ sees late back) ∧ ¬ ∃ t, sees t face ∧ sees t back := by
  refine ⟨fun same => exclusive late (same ▸ firstLook) secondLook,
    ⟨early, firstLook⟩, ⟨late, secondLook⟩, ⟨retention, secondLook⟩, ?_⟩
  rintro ⟨t, front, rear⟩
  exact exclusive t front rear

/-- I–II.4.3 s.c. The continuation of 2 Timothy 4:8 promises the crown also to others. With one other eligible person the athletic restriction fails. -/
theorem the_promise_to_all_who_love_the_appearing_excludes_an_exclusive_spiritual_prize
    {P : Type} (paul other : P) (lovesAppearing reserved : P → Prop)
    (distinct : paul ≠ other) (paulsCrown : reserved paul)
    (fellow : lovesAppearing other) (promise : ∀ p, lovesAppearing p → reserved p) :
    reserved paul ∧ reserved other ∧ ¬ (∀ x y, reserved x → reserved y → x = y) :=
  ⟨paulsCrown, promise _ fellow, fun sole => distinct (sole _ _ paulsCrown (promise _ fellow))⟩

/-- I–II.4.4 arg. 1 and ad 1. The retraction leaves two terms unspecified. Allow that even the same object can be known under different modes. -/
theorem knowing_some_truths_leaves_open_the_mode_in_which_goodness_is_known
    {P O M : Type} (person : P) (goodness : O) (report vision : M)
    (knows : P → O → M → Prop) (pure : P → Prop)
    (cognition : knows person goodness report) (impure : ¬ pure person)
    (condition : ∀ p, knows p goodness vision → pure p) :
    report ≠ vision ∧ ¬ knows person goodness vision ∧
      ¬ (∀ p o m, knows p o m → pure p) := by
  have unseen : ¬ knows person goodness vision := fun h => impure (condition _ h)
  exact ⟨fun same => unseen (same ▸ cognition), unseen, fun all => impure (all _ _ _ cognition)⟩

end Aquinas.SightMemoryAndTheCrownPromisedToMany
