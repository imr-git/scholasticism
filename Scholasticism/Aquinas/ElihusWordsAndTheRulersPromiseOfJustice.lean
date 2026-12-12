import Scholasticism.Aquinas.PersonsWrongedAndPersonsResponsible

namespace Aquinas.ElihusWordsAndTheRulersPromiseOfJustice

/-- I-II.73.9 s.c. Read alongside Aquinas’s exposition of Job 34:18–19. The dignity of the addressee does not by itself determine what the speaker does. -/
theorem a_rebuke_for_breach_of_office_and_an_injurious_accusation_can_address_the_same_ruler
    {A P : Type} (publicRebuke insult : A) (ruler : P)
    (addressed : A → P) (justified injurious : A → Prop)
    (same : addressed publicRebuke = ruler ∧ addressed insult = ruler)
    (occasion : justified publicRebuke ∧ injurious insult)
    (distinction : ∀ a, justified a → ¬ injurious a) :
    publicRebuke ≠ insult ∧
    ¬ (∀ a, addressed a = ruler → injurious a) ∧
    ¬ (∀ a b, addressed a = addressed b → (injurious a ↔ injurious b)) := by
  have clear := distinction publicRebuke occasion.1
  have diff : publicRebuke ≠ insult := fun eq => clear (eq ▸ occasion.2)
  exact ⟨diff, fun all => clear (all publicRebuke same.1),
    fun all => clear ((all publicRebuke insult (same.1.trans same.2.symm)).2 occasion.2)⟩

end Aquinas.ElihusWordsAndTheRulersPromiseOfJustice
