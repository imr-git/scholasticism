import Scholasticism.Aquinas.TheObjectOfVision
import Scholasticism.Aquinas.ContemplationAndItsLimits

namespace Aquinas.ThePromisedVisionAndTheFeastWithTheAngels

/-- I–II.3.5 s.c. In De Trinitate I.8.17 Augustine distinguishes faith and hope during the journey from the promised contemplation. His premise about hope concerns the very thing that will be seen. -/
theorem hope_can_prepare_for_a_vision_that_supersedes_hope_of_the_same_thing
    {P T G : Type} (person : P) (before after : T) (good : G)
    (hopes sees : P → T → G → Prop)
    (hopeNow : hopes person before good) (visionThen : sees person after good)
    (unseen : ∀ p t g, hopes p t g → ¬ sees p t g) :
    ¬ sees person before good ∧ ¬ hopes person after good ∧ before ≠ after :=
  ⟨unseen _ _ _ hopeNow, fun h => unseen _ _ _ h visionThen,
    fun same => unseen _ _ _ hopeNow (same ▸ visionThen)⟩

/-- I–II.3.6–7, contrary authorities. Jeremiah names God as exercising mercy, judgment and justice. What is known of a subject does not have to be identical to the subject known. -/
theorem a_subject_of_rightful_glory_does_not_make_each_of_its_descriptions_the_final_object
    {G D : Type} (last god : G) (mercy justice : D)
    (beatifying glory : G → Prop) (ascribed : D → G → Prop)
    (experienced : beatifying last) (bridge : ∀ x, beatifying x → glory x)
    (prophet : ∀ x, glory x → x = god)
    (merciful : ascribed mercy god) (just : ascribed justice god) (distinct : mercy ≠ justice) :
    last = god ∧ ascribed mercy last ∧ ascribed justice last ∧
      ¬ (∀ p q, ascribed p last → ascribed q last → p = q) := by
  have only := Aquinas.TheObjectOfVision.jeremiahs_object_of_final_glory_identifies_the_end_of_blessed_knowledge
    last god beatifying glory experienced bridge prophet
  subst last
  exact ⟨rfl, merciful, just, fun all => distinct (all _ _ merciful just)⟩

/-- I–II.3.7 arg. 1. Gregory’s Homily on the Gospels XXVI.10 distinguishes the recurring Paschal observance from participation in the eternal feast. The same outward attendance can leave the latter undecided. -/
theorem recurring_attendance_at_easter_does_not_decide_participation_in_the_eternal_feast
    : ∃ (atEaster : Bool → Nat → Prop) (joins : Bool → Prop),
      (∀ year, atEaster true year ∧ atEaster false year) ∧
      joins true ∧ ¬ joins false ∧ ¬ (∀ p, (∀ year, atEaster p year) → joins p) := by
  refine ⟨fun _ _ => True, fun p => p = true, fun _ => ⟨trivial, trivial⟩, rfl, by decide, ?_⟩
  intro all
  have impossible := all false (fun _ => trivial)
  cases impossible

/-- I–II.3.8 s.c. First John 3:2 distinguishes what is already known of a future manifestation from the as yet unrevealed condition of the children of God. Suppose one feature is unspecified. -/
theorem a_promise_of_vision_and_likeness_does_not_settle_every_detail_of_the_future
    {S : Type} (one other : S) (appears resembles sees extra : S → Prop)
    (first : appears one) (second : appears other)
    (promise : ∀ s, appears s → resembles s ∧ sees s)
    (yes : extra one) (no : ¬ extra other) :
    (∃ s, resembles s ∧ sees s) ∧
      (∃ s, appears s ∧ resembles s ∧ sees s ∧ extra s) ∧
      (∃ s, appears s ∧ resembles s ∧ sees s ∧ ¬ extra s) := by
  have promised := Aquinas.TheObjectOfVision.the_promised_manifestation_supplies_a_witness_of_likeness_and_vision
    appears resembles sees ⟨one, first⟩ promise
  exact ⟨promised, ⟨one, first, (promise _ first).1, (promise _ first).2, yes⟩,
    ⟨other, second, (promise _ second).1, (promise _ second).2, no⟩⟩

end Aquinas.ThePromisedVisionAndTheFeastWithTheAngels
