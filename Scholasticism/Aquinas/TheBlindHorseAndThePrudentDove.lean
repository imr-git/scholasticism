import Scholasticism.Aquinas.MoralVirtueDivision
import Scholasticism.Aquinas.MoralHabitCauses

namespace Aquinas.TheBlindHorseAndThePrudentDove

/-- Both the due intention and a right taking of means belong to good
choice. Prudence presupposes the understanding of practical first principles. -/
theorem the_end_and_means_of_choice_require_prudence_and_understanding_without_requiring_every_art
    {A : Type} (moral chooses dueEnd fitMeans prudent understands learnedArt : A → Prop) (person : A)
    (formed : moral person) (election : ∀ a, moral a → chooses a)
    (parts : ∀ a, chooses a → dueEnd a ∧ fitMeans a) (direction : ∀ a, fitMeans a → prudent a)
    (principles : ∀ a, prudent a → understands a) (ordinary : ¬ learnedArt person) :
    (dueEnd person ∧ fitMeans person) ∧ (prudent person ∧ understands person) ∧
    ¬ (∀ a, moral a → learnedArt a) := by
  have needs := MoralVirtueDivision.good_choice_requires_prudence_and_first_principles
    moral chooses fitMeans prudent understands person formed election (fun a h => (parts a h).2) direction principles
  exact ⟨parts person (election person formed),needs,fun all => ordinary (all person formed)⟩

/-- The conformity of a natural movement to an order can occur without a
choice by the thing moved. A moral inclination is measured in the choice
of the person whose virtue it is. -/
theorem being_ordered_from_without_does_not_show_that_the_agent_can_choose_well_without_reason
    {S : Type} (ordered chooses moral inward : S → Prop) (stone person : S)
    (natural : ordered stone ∧ ¬ chooses stone) (virtue : moral person)
    (elective : ∀ s, moral s → chooses s) (rational : ∀ s, moral s → inward s) :
    (ordered stone ∧ ¬ moral stone) ∧ (chooses person ∧ inward person) ∧
    ¬ (∀ s, ordered s → moral s) := by
  have lacks := fun h => natural.2 (elective stone h)
  exact ⟨⟨natural.1,lacks⟩,⟨elective person virtue,rational person virtue⟩,fun all => lacks (all stone natural.1)⟩

/-- The same subject can be practically prudent and innocent of worldly
craftiness. Being prudent in matters for action is weaker than expertise
in every domain. -/
theorem the_prudent_and_simple_agent_is_a_counterexample_to_the_need_for_universal_cleverness
    {A F : Type} (judges : A → F → Prop) (prudent crafty : A → Prop) (person : A) (deed trade : F)
    (necessary : prudent person) (simple : ¬ crafty person) (inAction : judges person deed)
    (untrained : ¬ judges person trade) :
    (prudent person ∧ ¬ crafty person) ∧ deed ≠ trade ∧ ¬ (∀ a, prudent a → ∀ f, judges a f) := by
  exact ⟨⟨necessary,simple⟩,fun eq => untrained (eq ▸ inAction),fun h => untrained (h person necessary trade)⟩

/-- A natural beginning may require further formation. In the blind-horse
comparison a stronger impulse along a bad course can intensify its harm. -/
theorem a_stronger_natural_impulse_need_not_improve_an_unseeing_course
    {P : Type} (apt begins needsPractice complete : P → Prop) (learner : P)
    (present : apt learner) (start : ∀ p, apt p → begins p) (lacks : needsPractice learner)
    (formed : ∀ p, complete p → ¬ needsPractice p) :
    (begins learner ∧ ¬ complete learner) ∧
    (∃ harm : Nat → Nat, harm 1 < harm 2 ∧ ¬ (∀ s t, s < t → harm t ≤ harm s)) := by
  have beginning := MoralHabitCauses.natural_beginning_and_acquired_completion
    apt begins needsPractice complete learner present start lacks formed
  refine ⟨beginning,fun speed => speed,by decide,?_⟩
  exact fun h => (by decide : ¬ 2 ≤ 1) (h 1 2 (by decide))

end Aquinas.TheBlindHorseAndThePrudentDove
