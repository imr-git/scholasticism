import Scholasticism.Aquinas.MoralVirtueDivision
import Scholasticism.Aquinas.MoralTheologicalVirtues

namespace Aquinas.TwoNaturalPrinciplesAndTheMeasureOfGrace

/-- Classify the habit by the power it perfects. The agreement of prudence
with the moral virtues in subject matter need not give it their subject. -/
theorem a_habit_can_fall_under_the_intellectual_division_and_share_its_matter_with_character
    {H P : Type} (human : H → Prop) (faculty : H → P) (reason appetite : P)
    (intellectual moral practical : H → Prop) (prudence character : H)
    (scope : ∀ h, human h → faculty h = reason ∨ faculty h = appetite)
    (rational : ∀ h, faculty h = reason → intellectual h)
    (appetitive : ∀ h, faculty h = appetite → moral h) (virtue : human prudence)
    (judges : faculty prudence = reason) (field : practical prudence ∧ practical character)
    (different : ¬ moral prudence) :
    (intellectual prudence ∨ moral prudence) ∧ intellectual prudence ∧
    (practical character ∧ ¬ (∀ h, practical h → moral h)) := by
  exact ⟨MoralVirtueDivision.two_principles_classify_human_virtue human faculty reason appetite
    intellectual moral prudence virtue scope rational appetitive,rational prudence judges,
    ⟨field.2,fun all => different (all prudence field.1)⟩⟩

/-- A person can stand firm under excessive passions while the sensitive
faculty still lacks the habit bringing it into conformity with reason. -/
theorem resisting_a_disordered_movement_does_not_establish_a_fully_formed_appetite
    {P : Type} (stands excess harmony complete : P → Prop) (strong : P)
    (holds : stands strong) (struggle : excess strong)
    (formation : ∀ p, harmony p → ¬ excess p) (both : ∀ p, complete p → stands p ∧ harmony p) :
    (stands strong ∧ ¬ harmony strong ∧ ¬ complete strong) ∧ ¬ (∀ p, stands p → complete p) := by
  have lacks := fun h => formation strong h struggle
  have lacksCompletion := fun h => lacks (both strong h).2
  exact ⟨⟨holds,lacks,lacksCompletion⟩,fun all => lacksCompletion (all strong holds)⟩

/-- Given an action which requires a suitably disposed instrument as well
as a formed principal agent, perfection of the latter cannot suffice. -/
theorem the_principal_agents_excellence_cannot_supply_the_missing_disposition_of_an_instrument
    {A I : Type} (skilled : A → Prop) (fit : I → Prop) (perfect : A → I → Prop)
    (maker : A) (good poor : I) (expert : skilled maker) (success : perfect maker good)
    (broken : ¬ fit poor) (needs : ∀ a i, perfect a i → skilled a ∧ fit i) :
    (fit good ∧ good ≠ poor) ∧ (skilled maker ∧ ¬ perfect maker poor) ∧
    ¬ (∀ a i, skilled a → perfect a i) := by
  have usable := (needs maker good success).2
  have fails := fun h => broken (needs maker poor h).2
  exact ⟨⟨usable,fun eq => broken (eq ▸ usable)⟩,⟨expert,fails⟩,fun all => fails (all maker poor expert)⟩

/-- The supernatural end and the gift directing to it are distinct
premises. A division covering virtues at the natural measure supplies
neither premise; together with proportion they give a superadded principle. -/
theorem the_gift_for_a_supernatural_end_requires_a_principle_beyond_the_natural_measure
    {P G : Type} (natural : P → Prop) (directs : P → G → Prop) (withinNature : G → Prop) (beatitude : G)
    (participation : ¬ withinNature beatitude) (proportion : ∀ p g, natural p → directs p g → withinNature g)
    (gift : ∃ p, directs p beatitude) :
    (∃ p, directs p beatitude ∧ ¬ natural p) ∧ ¬ (∀ p, directs p beatitude → natural p) := by
  have added := MoralTheologicalVirtues.supernatural_end_requires_a_superadded_principle natural directs withinNature
    beatitude participation proportion gift
  obtain ⟨p,leads,beyond⟩ := added
  exact ⟨⟨p,leads,beyond⟩,fun all => beyond (all p leads)⟩

end Aquinas.TwoNaturalPrinciplesAndTheMeasureOfGrace
