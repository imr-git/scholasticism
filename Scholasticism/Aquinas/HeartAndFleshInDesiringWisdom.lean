import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.ThreeWaysOfLovingAGood

namespace Aquinas.HeartAndFleshInDesiringWisdom

/-- I-II.30.1 arg. 1 and ad 1. Start from intellectual love for wisdom
in I-II.26.1. A bodily performance serving that good can follow from an
intense higher desire without making wisdom the direct object of sense. -/
theorem bodily_service_to_wisdom_can_follow_an_intellectual_appetite_without_sensing_wisdom
    {G Act : Type} (wisdom : G)
    (higher sensory sensed : G → Prop) (cherished : higher wisdom) (beyond : ¬ sensed wisdom)
    (restriction : ∀ g, sensory g → sensed g)
    (intense : G → Prop) (embodied : Act → Prop) (serves : Act → G → Prop)
    (strength : intense wisdom) (overflows : ∀ g, higher g → intense g → ∃ a, embodied a ∧ serves a g)
    : higher wisdom ∧ ¬ sensory wisdom ∧ ∃ service, embodied service ∧ serves service wisdom := by
  have discrimination := Aquinas.ThreeWaysOfLovingAGood.loving_wisdom_intellectually_leaves_sensory_loves_faculty_determinate
    wisdom higher sensory sensed cherished beyond restriction
  obtain ⟨a, bodily, aim⟩ := overflows wisdom discrimination.1.1 strength
  exact ⟨discrimination.1.1, discrimination.1.2, a, bodily, aim⟩

/-- I-II.30.1 s.c., co. Narrow the range of the appetite through both the
object and its mode. Desire for an intelligible delight is a counterexample
to indiscriminately classifying every desire for pleasure as this passion. -/
theorem the_classification_by_sensible_pleasure_leaves_an_intellectual_delight_outside_its_range
    {A G : Type} (strict sensitive pleasure : A → Prop) (seeks : A → G → Prop)
    (sensible : G → Prop) (a b : A) (h : strict a)
    (scope : ∀ x, strict x → ∃ g, seeks x g ∧ sensible g)
    (power : ∀ x g, seeks x g → sensible g → sensitive x)
    (rationalJoy : pleasure b) (intellectualOnly : ¬ sensitive b) :
    sensitive a ∧ (pleasure b ∧ ¬ strict b) ∧ a ≠ b := by
  have range := fun x => Aquinas.MoralDesire.concupiscence_is_sensitive_appetite strict sensitive seeks sensible x scope power
  have s := range a h
  exact ⟨s, ⟨rationalJoy, fun hb => intellectualOnly (range b hb)⟩,
    fun eq => intellectualOnly (eq ▸ s)⟩

/-- I-II.30.1 arg. 2 and ad 2. The good sought by ordinary desire may
belong to either appetite. The two expressions in Psalm 118:20 cannot
force the technical classification by their occurrence together. -/
theorem a_desire_for_the_commandments_does_not_put_every_desire_in_the_sensitive_appetite :
    ∃ (desires strictlyCraves : Bool → Prop), (∀ a, strictlyCraves a → desires a) ∧
      (∃ a, strictlyCraves a) ∧ desires true ∧ ¬ strictlyCraves true ∧
      ¬ (∀ a, desires a → strictlyCraves a) := by
  exact ⟨fun _ => True, fun a => a = false, fun _ _ => trivial, ⟨false, rfl⟩,
    trivial, by decide, fun all => Bool.noConfusion (all true trivial)⟩

/-- I-II.30.1 arg. 3 and ad 3. Having a natural inclination toward a
proper good does not entail having the appetitive power to pursue an
apprehended good. The vegetative power supplies a witness to the gap. -/
theorem the_natural_inclination_of_each_power_to_its_good_does_not_make_each_one_concupiscible
    {F G : Type} (proper : F → G) (inclines seeksKnown : F → G → Prop)
    (vegetative : F) (concupiscible appetitive : F → Prop)
    (natural : ∀ f, inclines f (proper f)) (nonAppetitive : ¬ appetitive vegetative)
    (knowledge : ∀ f g, seeksKnown f g → appetitive f)
    (strict : ∀ f, concupiscible f → ∃ g, seeksKnown f g) :
    inclines vegetative (proper vegetative) ∧ (¬ ∃ g, seeksKnown vegetative g) ∧
      ¬ (∀ f, concupiscible f) := by
  have none : ¬ ∃ g, seeksKnown vegetative g := fun ⟨g,h⟩ => nonAppetitive (knowledge _ g h)
  exact ⟨natural _, none, fun all => none (strict _ (all _))⟩

/-- I-II.30.1 co. and ad 1 explicitly anticipate I-II.31.4. The
intellectual delight can have an embodied consequence without becoming
a sensory pleasure through that consequence. -/
theorem a_bodily_expression_of_intellectual_delight_is_distinct_from_the_delight_it_expresses
    {A : Type} (act sign : A) (known repose joy bodily organ : A → Prop)
    (expresses : A → A → Prop) (intellectual : known act ∧ repose act)
    (rationalJoy : ∀ x, known x → repose x → joy x)
    (withoutOrgan : ¬ organ act) (sensory : ∀ x, bodily x → organ x)
    (expression : expresses sign act) (embodied : organ sign) :
    joy act ∧ ¬ bodily act ∧ expresses sign act ∧ sign ≠ act := by
  obtain ⟨delight, limit⟩ := Aquinas.MoralDelight.joy_in_intellectual_appetite
    known repose joy bodily organ act intellectual rationalJoy withoutOrgan sensory
  exact ⟨delight, limit, expression, fun same => withoutOrgan (same ▸ embodied)⟩

end Aquinas.HeartAndFleshInDesiringWisdom
