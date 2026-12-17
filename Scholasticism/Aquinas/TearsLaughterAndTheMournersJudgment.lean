import Scholasticism.Aquinas.ReliefAndTheMemoryOfALostFriend
import Scholasticism.Aquinas.TheUnwelcomeTaskAndTheWorkOfRelief

namespace Aquinas.TearsLaughterAndTheMournersJudgment

/-- The outward act can alter attention while its occasion persists.
Tears, groaning and speech are examples of such manifestations. -/
theorem giving_grief_outward_expression_can_divide_the_attention_previously_fixed_on_it
    {T : Type} (enclosed expressed : T) (loss : T → Prop) (outward inward pain : T → Nat)
    (remains : loss enclosed ∧ loss expressed) (manifest : outward enclosed < outward expressed)
    (redistributes : ∀ x y, outward x < outward y → inward y < inward x)
    (concentration : ∀ x y, inward x < inward y → pain x < pain y) :
    (loss expressed ∧ inward expressed < inward enclosed) ∧
      pain expressed < pain enclosed ∧ ¬ (∀ x y, loss x → loss y → pain x = pain y) := by
  have attention := redistributes enclosed expressed manifest
  have decrease := concentration expressed enclosed attention
  exact ⟨⟨remains.2,attention⟩,decrease,fun all => Nat.ne_of_lt decrease (all expressed enclosed remains.2 remains.1)⟩

/-- The second explanation passes from the fitting expression to
the resulting pleasure and from pleasure to relief. It does not
require that the loss itself cease to be unwelcome. -/
theorem an_outward_lament_can_relieve_the_mourner_while_its_object_remains_unwelcome
    {A : Type} (loss lament : A) (grieved performed fits pleasant rests : A → Prop)
    (expresses relieves : A → A → Prop) (unwelcome : grieved loss ∧ ¬ fits loss)
    (utterance : performed lament ∧ expresses lament loss)
    (expression : ∀ a b, expresses a b → grieved b → fits a)
    (congruity : ∀ a, fits a → pleasant a) (repose : ∀ a, pleasant a → rests a)
    (help : ∀ a b, rests a → grieved b → relieves a b) :
    (grieved loss ∧ ¬ fits loss) ∧ (fits lament ∧ relieves lament loss) := by
  have fitting := TheUnwelcomeTaskAndTheWorkOfRelief.a_lament_can_be_fitting_without_making_the_loss_it_expresses_welcome
    loss lament grieved performed fits expresses unwelcome utterance expression
  have relief := ReliefAndTheMemoryOfALostFriend.any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source
    pleasant rests grieved relieves repose help lament loss (congruity lament fitting.1.2.2) unwelcome.1
  exact ⟨unwelcome,fitting.1.2.2,relief⟩

/-- A causal sequence can pass through a later moderating effect.
This finite example refutes the first objection's universal maxim
while preserving the causal order from grief to its expression. -/
theorem a_later_effect_can_reduce_the_intensity_of_the_grief_that_produced_it
    (initial relief : Nat) (actual : 0 < relief) (limited : relief < initial) :
    (0 < initial - relief ∧ initial - relief < initial) ∧
      ¬ (∀ amount, 0 < amount → amount < initial → initial ≤ initial - amount) := by
  have partly := ReliefAndTheMemoryOfALostFriend.a_pleasure_can_lessen_a_grief_it_is_not_yet_strong_enough_to_expel initial relief actual limited
  exact ⟨partly.1,fun all => Nat.not_le_of_gt partly.1.2 (all relief actual limited)⟩

/-- Augustine reports a little repose while the bereavement lasts.
The formal account of congruent expression does not entail that an
episode which brings relief must extinguish grief completely. -/
theorem augustines_little_repose_in_tears_is_consistent_with_continuing_to_grieve
    {E : Type} (account : MoralSorrowRemedies.Account E) (tears : E)
    (expresses fits grieving : E → Prop) (weeps : expresses tears) (still : grieving tears)
    (appropriate : ∀ e, expresses e → fits e) (pleases : ∀ e, fits e → account.pleasant e) :
    (account.relievesSorrow tears ∧ grieving tears) ∧ ¬ (∀ e, account.relievesSorrow e → ¬ grieving e) := by
  have relief := MoralSorrowRemedies.weeping_fits_the_disposition account expresses fits weeps appropriate pleases
  exact ⟨⟨relief,still⟩,fun all => all tears relief still⟩

/-- Ordinary laughter returns a congruent expression to a joyful subject.
Excess can cut short that effect accidentally. The common causal
pattern of laughter and tears leaves the direction of change open. -/
theorem two_congruent_expressions_can_have_opposite_effects_on_the_affects_that_evoke_them
    {E : Type} (laugh lament excessive : E) (joyful mournful fits excess increases lessens : E → Prop)
    (joy : joyful laugh ∧ fits laugh ∧ ¬ excess laugh) (grief : mournful lament ∧ fits lament)
    (reinforces : ∀ e, joyful e → fits e → ¬ excess e → increases e)
    (counteracts : ∀ e, mournful e → fits e → lessens e)
    (opposed : ∀ e, increases e → ¬ lessens e)
    (accident : joyful excessive ∧ excess excessive ∧ ¬ increases excessive) :
    (increases laugh ∧ lessens lament) ∧ ¬ (∀ e, fits e → lessens e) ∧
      ¬ (∀ e, joyful e → increases e) := by
  have ordinary := reinforces laugh joy.1 joy.2.1 joy.2.2
  exact ⟨⟨ordinary,counteracts lament grief.1 grief.2⟩,fun all => opposed laugh ordinary (all laugh joy.2.1),
    fun all => accident.2.2 (all excessive accident.1)⟩

/-- In ad 3 the mourner appraises both the loss and the act now
performed. A laugh that slips out can itself occasion sorrow when
the mourner thinks a different expression is due. -/
theorem an_involuntary_laugh_can_grieve_a_mourner_who_judges_it_unfitting
    {A : Type} (cry laugh : A) (occurs picturesLoss seemsDue objectGrief gladAtAct grievesAtAct : A → Prop)
    (weeps : occurs cry ∧ picturesLoss cry ∧ seemsDue cry) (slips : occurs laugh ∧ ¬ seemsDue laugh)
    (memory : ∀ a, picturesLoss a → objectGrief a)
    (approval : ∀ a, occurs a → seemsDue a → gladAtAct a)
    (disapproval : ∀ a, occurs a → ¬ seemsDue a → grievesAtAct a) :
    (objectGrief cry ∧ gladAtAct cry) ∧ (grievesAtAct laugh ∧ ¬ seemsDue laugh) :=
  ⟨⟨memory cry weeps.2.1,approval cry weeps.1 weeps.2.2⟩,disapproval laugh slips.1 slips.2,slips.2⟩

end Aquinas.TearsLaughterAndTheMournersJudgment
