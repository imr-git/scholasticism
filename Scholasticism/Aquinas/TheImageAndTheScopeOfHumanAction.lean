import Scholasticism.Aquinas.Prologues
import Scholasticism.Aquinas.ReasonGraceAndTheImageOfTheBlessed
import Scholasticism.Aquinas.ActionForAnEnd

namespace Aquinas.TheImageAndTheScopeOfHumanAction

/-- I–II general prologue with I.93.4 ad 2. A loss of likeness in virtue leaves open a person's exercise of rational and voluntary agency. -/
theorem the_natural_image_leaves_even_a_sinner_among_the_principles_of_deliberate_acts
    {Person Act : Type} (person : Person) (sinful likeness capacity image intellect free : Person → Prop)
    (elects governs : Person → Act → Prop) (state : sinful person ∧ capacity person)
    (loss : ∀ p, sinful p → ¬ likeness p) (nature : ∀ p, capacity p → image p)
    (reading : ∀ p, image p → intellect p ∧ free p) (election : ∃ a, elects person a)
    (exercise : ∀ p a, intellect p → free p → elects p a → governs p a) :
    ¬ likeness person ∧ free person ∧ ∃ a, elects person a ∧ governs person a := by
  have retained := Aquinas.Prima.a_loss_of_moral_likeness_does_not_show_that_a_sinner_has_lost_the_capacity_to_know_and_love_god
    Person person sinful likeness capacity image state loss nature
  exact ⟨retained.1.1, Aquinas.Prologues.the_divine_image_introduces_the_human_agent_as_a_principle
    person image intellect free elects governs retained.1.2 reading election exercise⟩

/-- I–II.1.1 co. and ad 3. The domain of properly human action is selected act by act, even when the agent is the same. -/
theorem one_persons_mastery_of_a_choice_is_consistent_with_an_unconsidered_gesture_having_only_an_imagined_end
    {Act End : Type} (choice gesture : Act) (belongs proper master deliberated setsEnd : Act → Prop)
    (elicits intends imagines : Act → End → Prop)
    (chosen : proper choice) (fromAgent : ∀ a, proper a → belongs a) (occurs : belongs gesture)
    (domain : ∀ a, proper a → master a) (freedom : ∀ a, master a → deliberated a)
    (will : ∀ a, deliberated a → ∃ g, elicits a g) (object : ∀ a g, elicits a g → intends a g)
    (aim : ∀ a, proper a → setsEnd a) (unconsidered : ¬ setsEnd gesture)
    (imagined : ∃ g, imagines gesture g) :
    (belongs choice ∧ master choice ∧ ∃ g, intends choice g) ∧ (belongs gesture ∧ ∃ g, imagines gesture g) ∧
      ¬ proper gesture ∧ choice ≠ gesture := by
  have c := Aquinas.ActionForAnEnd.acting_under_rational_mastery_gives_an_intended_good
    choice proper master deliberated elicits intends chosen domain freedom will object
  have h := Aquinas.ActionForAnEnd.an_imagined_end_can_belong_to_a_movement_outside_deliberated_human_action
    gesture belongs proper setsEnd imagines occurs imagined aim unconsidered
  exact ⟨⟨fromAgent choice chosen, c⟩, ⟨h.1, h.2.1⟩, h.2.2, fun eq => h.2.2 (eq ▸ chosen)⟩

end Aquinas.TheImageAndTheScopeOfHumanAction
