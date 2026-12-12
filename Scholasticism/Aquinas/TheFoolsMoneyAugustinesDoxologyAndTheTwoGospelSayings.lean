import Scholasticism.Aquinas.WealthAndHonor
import Scholasticism.Aquinas.FameAndPower

namespace Aquinas.TheFoolsMoneyAugustinesDoxologyAndTheTwoGospelSayings

/-- I–II.2.1 ad 2. Proverbs 17:16 in Hebrew mentions both a person with purchasing means and the absence of a heart. The condition on the purchaser is distinguishable from Aquinas's additional premise about the sale of spiritual goods. -/
theorem a_fool_holding_the_price_still_needs_a_receptive_heart_to_acquire_wisdom
    {Person : Type} (fool : Person) (holdsPrice hasHeart learns : Person → Prop)
    (funds : holdsPrice fool) (receptivity : ∀ p, learns p → hasHeart p) (lacks : ¬ hasHeart fool) :
    (holdsPrice fool ∧ ¬ learns fool) ∧ ¬ (∀ p, holdsPrice p → learns p) ∧
      ¬ (∀ p, holdsPrice p → hasHeart p) := by
  have unable : ¬ learns fool := fun h => lacks (receptivity _ h)
  exact ⟨⟨funds, unable⟩, fun all => unable (all _ funds), fun all => lacks (all _ funds)⟩

/-- I–II.2.3 co. Augustine, Against Maximinus II.13.2, reads Romans 16:27. The Father already has wisdom while the nations come to recognize him through Christ. Dating their praise cannot date the origin of divine wisdom. -/
theorem making_god_known_to_the_nations_need_not_make_the_father_wise
    {Time : Type} (before after : Time) (wise madeKnown praised : Time → Prop)
    (divineWisdom : ∀ t, wise t)
    (hidden : ¬ madeKnown before) (manifest : madeKnown after)
    (proclamation : ∀ t, madeKnown t → praised t) :
    (wise before ∧ ¬ madeKnown before) ∧ (wise after ∧ praised after) ∧
      before ≠ after ∧ ¬ (∀ t, wise t ↔ madeKnown t) := by
  exact ⟨⟨divineWisdom _, hidden⟩, ⟨divineWisdom _, proclamation _ manifest⟩,
    fun eq => hidden (eq ▸ manifest), fun both => hidden ((both _).1 (divineWisdom _))⟩

/-- I–II.2.3 ad 1. A model of Mark's warning, with separate witnesses for shame and confession, need not satisfy Luke's affirmative promise. The positive clause is an additional textual premise. -/
theorem marks_warning_alone_leaves_open_the_acknowledgment_promised_in_luke
    : ∃ (ashamed confesses disowned acknowledged : Bool → Prop),
      (∀ p, ashamed p → disowned p) ∧ (∀ p, confesses p → ¬ ashamed p) ∧
      (∃ p, ashamed p ∧ disowned p) ∧ ∃ p, confesses p ∧ ¬ acknowledged p := by
  refine ⟨(· = false), (· = true), (· = false), fun _ => False, fun _ h => h, ?_,
    ⟨false, rfl, rfl⟩, true, rfl, id⟩
  intro p confession shame
  exact Bool.noConfusion (confession.symm.trans shame)

end Aquinas.TheFoolsMoneyAugustinesDoxologyAndTheTwoGospelSayings
