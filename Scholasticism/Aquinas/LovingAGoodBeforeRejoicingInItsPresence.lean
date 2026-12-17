import Scholasticism.Aquinas.PresenceAndRectitude

namespace Aquinas.LovingAGoodBeforeRejoicingInItsPresence

/-- I–II.4.3 arg. 3 and ad 3. Pa matches the good with love. The very appetite which loves the absent good can hold and enjoy it after attainment. -/
theorem the_good_loved_while_absent_cannot_yet_be_held_as_present
    {S G : Type} (before after : S) (g : G) (loves hopes sees present rejoices holds : S → G → Prop)
    (initial : loves before g ∧ hopes before g) (later : loves after g ∧ sees after g)
    (absence : ∀ s a, hopes s a → ¬ present s a) (sight : ∀ s a, sees s a → present s a)
    (rest : ∀ s a, loves s a → present s a → rejoices s a)
    (object : ∀ s a, rejoices s a → present s a)
    (possession : ∀ s a, holds s a ↔ present s a) :
    (loves before g ∧ ¬ holds before g ∧ ¬ rejoices before g) ∧
      (loves after g ∧ holds after g ∧ rejoices after g) := by
  obtain ⟨love, noJoy, here, joy⟩ :=
    Aquinas.PresenceAndRectitude.a_single_appetite_can_love_and_hope_then_possess_and_rejoice_in_the_same_good
      before after g loves hopes sees present rejoices initial later absence sight rest object
  exact ⟨⟨love, fun h => absence _ _ initial.2 ((possession _ _).mp h), noJoy⟩,
    ⟨later.1, (possession _ _).mpr here, joy⟩⟩

end Aquinas.LovingAGoodBeforeRejoicingInItsPresence
