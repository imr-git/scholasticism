import Scholasticism.Aquinas.MoralAngerCauses
import Scholasticism.Aquinas.MoralSorrowRemedies
import Scholasticism.Aquinas.WhoseInjuryMovesSomeoneToAnger

namespace Aquinas.AnInsultToTheOratorAndTheGriefOfTheSick

/-- The orator's case concerns the field in which he excels. The sick person's case
concerns susceptibility to suffering a loss. Either can predispose to anger without the other. -/
theorem the_orator_and_the_sick_person_can_be_disposed_to_anger_by_independent_routes
    {P : Type} (slightedInArt vulnerable seesInjustice grieves disposed : P → Prop) (orator patient : P)
    (insult : slightedInArt orator) (ill : vulnerable patient)
    (mismatch : ∀ x, slightedInArt x → seesInjustice x)
    (injury : ∀ x, vulnerable x → grieves x)
    (motive : ∀ x, seesInjustice x → disposed x) (affection : ∀ x, grieves x → disposed x)
    (resilient : ¬ vulnerable orator) (unconnected : ¬ slightedInArt patient) :
    (disposed orator ∧ disposed patient) ∧
    ¬ (∀ x, disposed x → vulnerable x) ∧ ¬ (∀ x, disposed x → slightedInArt x) := by
  have pair := MoralAngerCauses.excellence_and_vulnerability_can_both_favor_anger
    slightedInArt vulnerable seesInjustice grieves disposed orator patient insult ill mismatch injury motive affection
  exact ⟨pair, fun h => resilient (h orator pair.1), fun h => unconnected (h patient pair.2)⟩

/-- An insult in the acknowledged field of excellence can appear especially unfitting
while secure possession keeps the recipient from judging that he has lost anything. -/
theorem manifest_excellence_can_increase_the_reason_for_anger_while_preventing_grief_at_loss
    {E : Type} (secure slighted feelsLoss grieves undulySlighted angry : E → Prop) (e : E)
    (confidence : secure e) (affront : slighted e)
    (retains : ∀ i, secure i → ¬ feelsLoss i)
    (disproportion : ∀ i, secure i → slighted i → undulySlighted i)
    (loss : ∀ i, grieves i → feelsLoss i) (sorrow : ∀ i, angry i → grieves i) :
    undulySlighted e ∧ ¬ grieves e ∧ ¬ angry e ∧ ¬ (∀ i, undulySlighted i → angry i) := by
  have ground := disproportion e confidence affront
  have quiet := fun h => retains e confidence (loss e h)
  have calm := fun h => quiet (sorrow e h)
  exact ⟨ground, quiet, calm, fun h => calm (h e ground)⟩

/-- A suspicion about an insecure skill can make mockery hurt. A confident subject
can instead ascribe the same words to ignorance and find no sign of contempt in them. -/
theorem identical_mocking_words_need_not_give_two_hearers_the_same_ground_for_anger
    {E W : Type} (words : E → W) (suspectsDefect feelsLoss readsContempt ignorance : E → Prop)
    (first second : E) (shared : words first = words second)
    (suspects : suspectsDefect first) (stings : ∀ e, suspectsDefect e → feelsLoss e)
    (firstReading : readsContempt first) (excuse : ignorance second)
    (changed : ∀ e, ignorance e → ¬ readsContempt e) :
    feelsLoss first ∧ ¬ readsContempt second ∧
    ¬ (∀ a b, words a = words b → (readsContempt a ↔ readsContempt b)) := by
  have other := changed second excuse
  exact ⟨stings first suspects, other, fun h => other ((h first second shared).1 firstReading)⟩

/-- Aristotle's indignation at another's undeserved prosperity can arise in someone
who has suffered no personal affront. Only the comparison of what is fitting transfers to this argument. -/
theorem indignation_at_undeserved_good_fortune_can_occur_without_anger_over_a_personal_injury
    {P E : Type} (anger redress resistsAsOwn : P → E → Prop) (wrong : E → Prop)
    (observesMismatch indignant : P → Prop) (p : P) (e : E)
    (aim : ∀ x i, anger x i → redress x i) (prior : ∀ x i, redress x i → wrong i)
    (motive : ∀ x i, redress x i → resistsAsOwn x i)
    (sees : observesMismatch p) (distress : ∀ x, observesMismatch x → indignant x)
    (unrelated : ¬ resistsAsOwn p e) :
    indignant p ∧ ¬ anger p e ∧ ¬ (∀ x, indignant x → anger x e) := by
  have calm := (WhoseInjuryMovesSomeoneToAnger.the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern
    anger redress resistsAsOwn wrong p e aim prior motive).2 unrelated
  have indignation := distress p sees
  exact ⟨indignation, calm, fun h => calm (h p indignation)⟩

/-- Play, good hope, and the enjoyment of a completed work can relieve sorrow. The
same occasion can leave a ground for judging a particular slight especially unfitting. -/
theorem relief_from_sorrow_at_a_celebration_can_coexist_with_a_reason_to_resent_an_insult
    {E : Type} (model : MoralSorrowRemedies.Account E) (recreation success hope insultsExcellence reasonToResent : E → Prop)
    (peace : ∀ e, recreation e ∨ success e ∨ hope e → model.pleasant e)
    (respect : ∀ e, insultsExcellence e → reasonToResent e) (e : E)
    (occasion : recreation e ∨ success e ∨ hope e) (slight : insultsExcellence e) :
    model.relievesSorrow e ∧ reasonToResent e ∧ ¬ (∀ i, model.relievesSorrow i → ¬ reasonToResent i) := by
  have relief := MoralSorrowRemedies.pleasure_as_rest model (peace e occasion)
  have ground := respect e slight
  exact ⟨relief, ground, fun h => h e relief ground⟩

end Aquinas.AnInsultToTheOratorAndTheGriefOfTheSick
