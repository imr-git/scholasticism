import Scholasticism.Aquinas.MoralLove
import Scholasticism.Aquinas.RationalChoice

namespace Aquinas.ThreeWaysOfLovingAGood

open Aquinas.MoralPassions

/-- I-II.26.1 co., arg. 3, ad 3. Natural love names a connaturality.
An inanimate witness can be directed to its fitting end by the author
of its nature while lacking an apprehension of that end of its own. -/
theorem an_inanimate_inclination_can_have_a_known_end_without_knowledge_in_the_inclined_thing
    {Being End : Type} (body author : Being) (place : End)
    (fits knows naturallyLoves : Being → End → Prop) (vegetative : Being → Prop)
    (properPlace : fits body place) (order : ∀ x e, fits x e → knows author e)
    (proportion : ∀ x e, fits x e → naturallyLoves x e)
    (insensible : ¬ knows body place) (lifeless : ¬ vegetative body) :
    (naturallyLoves body place ∧ knows author place ∧ ¬ knows body place) ∧
    ¬ (∀ x e, naturallyLoves x e → vegetative x) ∧ body ≠ author := by
  have love := proportion body place properPlace
  have knowledge := order body place properPlace
  exact ⟨⟨love, knowledge, insensible⟩, fun all => lifeless (all body place love),
    fun same => insensible (same ▸ knowledge)⟩

/-- I-II.26.1 arg. 1, s.c., ad 1. The love of wisdom is intentional
and rational. That instance does not change the faculty to which sensory
love of simple good belongs. -/
theorem loving_wisdom_intellectually_leaves_sensory_loves_faculty_determinate
    {End : Type} (wisdom : End) (intellectuallyLoved sensiblyLoved sensed : End → Prop)
    (cherished : intellectuallyLoved wisdom) (beyondSense : ¬ sensed wisdom)
    (restriction : ∀ e, sensiblyLoved e → sensed e) :
    (intellectuallyLoved wisdom ∧ ¬ sensiblyLoved wisdom) ∧
    (objectOf .love = .good ∧ faculty .love = .concupiscible) ∧
    ¬ (∀ e, intellectuallyLoved e → sensiblyLoved e) := by
  have limit := fun h => beyondSense (restriction wisdom h)
  exact ⟨⟨cherished, limit⟩, Aquinas.MoralLove.sensitive_love_concupiscible,
    fun all => limit (all wisdom cherished)⟩

/-- I-II.26.1 arg. 2 and ad 2. Augustine's language is causal.
A love of the threatened good can cause fear without itself belonging
to fear's faculty. An effect need not share its cause's kind. -/
theorem love_can_cause_fear_across_the_two_sensitive_appetites
    (arisesFrom : Passion → Passion → Prop) (ground : arisesFrom .fear .love) :
    arisesFrom .fear .love ∧ faculty .fear ≠ faculty .love ∧
    ¬ (∀ p q, arisesFrom p q → faculty p = faculty q) := by
  have distinct : faculty .fear ≠ faculty .love := by decide
  exact ⟨ground, distinct, fun all => distinct (all _ _ ground)⟩

/-- I-II.26.1 co. A sensitive inclination in a human being can remain
sensitive and be subject to reason in its execution. Having an urge need
not give it the power to command the person's act. -/
theorem a_sensitive_inclination_can_be_felt_in_a_person_who_withholds_consent
    {Episode : Type} (urge : Episode) (felt carriedOut consented : Episode → Prop)
    (impulse : felt urge) (refusal : ¬ consented urge)
    (rule : ∀ x, carriedOut x → consented x) :
    (felt urge ∧ ¬ carriedOut urge) ∧ ¬ (∀ x, felt x → carriedOut x) := by
  have response := Aquinas.Prima.sensitive_urge_alone_does_not_command_human_action
    Episode urge felt carriedOut consented impulse refusal rule
  exact ⟨response, fun all => response.2 (all urge response.1)⟩

inductive AppetiteMode where
  | natural | sensitive | rational
  deriving DecidableEq

/-- “Follows” specifies the source of this inclination. An animal can also
know its food when a natural inclination to nourishment is under discussion. -/
def sourceOfInclination (followsOwnApprehension elicitedByFreeJudgment : Bool) : AppetiteMode :=
  if followsOwnApprehension then
    if elicitedByFreeJudgment then .rational else .sensitive
  else .natural

theorem the_three_appetites_are_distinguished_by_the_ground_of_their_inclination
    (own judgment : Bool) :
    (sourceOfInclination own judgment = .natural ↔ own = false) ∧
    (sourceOfInclination own judgment = .sensitive ↔ own = true ∧ judgment = false) ∧
    (sourceOfInclination own judgment = .rational ↔ own = true ∧ judgment = true) := by
  cases own <;> cases judgment <;> decide

end Aquinas.ThreeWaysOfLovingAGood
