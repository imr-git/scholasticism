import Scholasticism.Aquinas.MoralHope
import Scholasticism.Aquinas.MoralDelightEffects
import Scholasticism.Aquinas.ThePsalmOfRemembranceAndHopeDeferred

namespace Aquinas.ThePloughmanAndTheDelayedHarvest

/-- The difficulty makes the work command attention, and the estimated
possibility lets effort continue. The argument does not ensure a harvest. -/
theorem attentiveness_and_perseverance_can_help_the_work_even_if_the_outcome_fails
    {A : Type} (act : A) (hopes arduous attainable attends persists succeeds : A → Prop)
    (hope : hopes act) (object : ∀ a, hopes a → arduous a ∧ attainable a)
    (attention : ∀ a, arduous a → attends a) (effort : ∀ a, attainable a → persists a)
    (loss : ¬ succeeds act) :
    (attends act ∧ persists act) ∧ ¬ (∀ a, attends a ∧ persists a → succeeds a) := by
  have engaged := MoralHope.hope_supports_attentive_effort hopes arduous attainable attends persists act object attention effort hope
  exact ⟨engaged,fun all => loss (all act engaged)⟩

/-- A second path goes from hope through the pleasure proper to the
work to the worker's more attentive and diligent execution. -/
theorem pleasure_in_the_work_can_transmit_the_effect_of_hope_to_diligent_performance
    {P A : Type} (p : P) (task : A) (hopes enjoys attends diligent : P → A → Prop)
    (hope : hopes p task) (joy : ∀ s a, hopes s a → enjoys s a)
    (attention : ∀ s a, enjoys s a → attends s a) (industry : ∀ s a, attends s a → diligent s a) :
    enjoys p task ∧ attends p task ∧ diligent p task := by
  have glad := joy p task hope
  have active := MoralDelightEffects.delight_indirectly_perfects_operation enjoys attends diligent p task glad attention industry
  exact ⟨glad,attention p task glad,active⟩

/-- Security concerns an evil thought avoidable. Security about one
danger need not remove the difficulty of the good for which one labors. -/
theorem safety_from_a_particular_harm_can_coexist_with_effort_for_a_difficult_good
    {A : Type} (careful careless : A) (secure difficult attends neglects : A → Prop)
    (safe : secure careful ∧ secure careless) (challenge : difficult careful) (easy : ¬ difficult careless)
    (care : ∀ a, difficult a → attends a) (attentive : ∀ a, attends a → ¬ neglects a)
    (neglect : neglects careless) :
    (secure careful ∧ ¬ neglects careful) ∧ (secure careless ∧ ¬ difficult careless ∧ neglects careless) ∧
    ¬ (∀ a, secure a → neglects a) := by
  have kept := attentive careful (care careful challenge)
  exact ⟨⟨safe.1,kept⟩,⟨safe.2,easy,neglect⟩,fun all => kept (all careful safe.1)⟩

/-- Proverbs names the sorrow attached to delay. Hope still gladdens
through the good a person expects. Both effects can bear on one work. -/
theorem sorrow_at_delay_leaves_room_for_pleasure_in_the_prospect_and_its_effect_on_work
    {G : Type} (g : G) (expected delayed held glad grieves diligent : G → Prop)
    (prospect : expected g) (waiting : delayed g) (absent : ¬ held g)
    (joy : ∀ x, expected x → glad x) (sorrow : ∀ x, delayed x → ¬ held x → grieves x)
    (work : ∀ x, glad x → diligent x) :
    (glad g ∧ grieves g ∧ diligent g) ∧ ¬ (∀ x, grieves x → ¬ diligent x) := by
  have shared := ThePsalmOfRemembranceAndHopeDeferred.hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person
    g expected delayed held glad grieves prospect waiting absent joy sorrow
  have active := work g shared.1
  exact ⟨⟨shared.1,shared.2.1,active⟩,fun all => all g shared.2.1 active⟩

/-- Aquinas's final reply distinguishes two ends in one person's conduct.
Despair about one can weaken pursuit of it even while hope about another
moves its pursuit. The latter effect cannot simply be assigned to despair. -/
theorem despair_about_one_end_and_hope_about_another_can_explain_two_different_acts
    {G : Type} (first second : G) (hopes despairs pursues : G → Prop)
    (loss : despairs first) (prospect : hopes second)
    (withdraw : ∀ g, despairs g → ¬ pursues g) (engage : ∀ g, hopes g → pursues g) :
    (despairs first ∧ ¬ pursues first) ∧ (hopes second ∧ pursues second) ∧
    first ≠ second ∧ ¬ (∀ g, despairs g → pursues g) := by
  have stops := withdraw first loss
  have goes := engage second prospect
  exact ⟨⟨loss,stops⟩,⟨prospect,goes⟩,fun eq => stops (eq ▸ goes),fun all => stops (all first loss)⟩

/-- The Apostle speaks of work undertaken in hope of a share. The norm
concerning workers does not imply that every one of them has already received one. -/
theorem a_workers_warrant_to_hope_for_a_share_is_distinct_from_present_receipt
    {P : Type} (ploughman thresher : P) (labors warranted received : P → Prop)
    (ploughs : labors ploughman) (threshes : labors thresher) (principle : ∀ p, labors p → warranted p)
    (awaits : ¬ received ploughman) :
    (warranted ploughman ∧ warranted thresher) ∧
    ¬ (∀ p, warranted p → received p) := by
  have ground := principle ploughman ploughs
  exact ⟨⟨ground,principle thresher threshes⟩,fun all => awaits (all ploughman ground)⟩

end Aquinas.ThePloughmanAndTheDelayedHarvest
