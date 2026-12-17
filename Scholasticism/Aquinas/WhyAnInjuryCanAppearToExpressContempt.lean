import Scholasticism.Aquinas.MoralAngerCauses
import Scholasticism.Aquinas.JudgingCommandingAndMovingToAct

namespace Aquinas.WhyAnInjuryCanAppearToExpressContempt

/-- The first argument is indexed to the person evaluating the treatment. Knowing that
an offender was justly punished does not settle a different person's judgment of a wrong. -/
theorem a_just_judgment_about_one_persons_treatment_does_not_settle_anothers_anger
    {P E : Type} (anger redress thinksUnjust : P → E → Prop) (self other : P) (e : E)
    (aim : ∀ x i, anger x i → redress x i) (due : ∀ x i, redress x i → thinksUnjust x i)
    (accepts : ¬ thinksUnjust self e) (resents : anger other e) :
    ¬ anger self e ∧ thinksUnjust other e ∧ self ≠ other := by
  have calm := MoralAngerCauses.anger_tracks_apparent_injustice anger redress thinksUnjust self e aim due accepts
  exact ⟨calm, due other e (aim other e resents), fun equal => calm (equal ▸ resents)⟩

/-- The same harm can be attributed to ignorance, passion or choice. An ordered model
permits residual anger in the middle case, and pardon can be appropriate without assent to the injury. -/
theorem injury_ascribed_to_ignorance_or_passion_can_leave_less_anger_than_a_deliberate_slight :
    let degree := fun ignorant passionate : Bool => if ignorant then 0 else if passionate then 1 else 2
    let mitigated := fun ignorant passionate : Bool => ignorant = true ∨ passionate = true
    degree true false = 0 ∧
    0 < degree false true ∧ degree false true < degree false false ∧
    mitigated true false ∧ mitigated false true ∧ ¬ mitigated false false := by decide

/-- A seeming slight can take the form of contempt, gratuitous obstruction, or an
insult. What the agent takes the slight to mean is the disregard of an excellence
sought through some good. The existence of that good need not establish actual contempt. -/
theorem an_apparent_loss_of_excellence_can_connect_each_of_the_three_forms_of_slighting_to_anger
    {E G : Type} (contempt spite insolence slighted ground : E → Prop)
    (threatens : E → G → Prop) (valued : G → Prop)
    (forms : ∀ e, slighted e ↔ contempt e ∨ spite e ∨ insolence e)
    (regard : ∀ e g, threatens e g → valued g → slighted e)
    (provokes : ∀ e, slighted e → ground e) :
    (∀ e, (contempt e ∨ spite e ∨ insolence e) → ground e) ∧
    (∀ e g, threatens e g → valued g → (contempt e ∨ spite e ∨ insolence e) ∧ ground e) := by
  refine ⟨fun e f => provokes e ((forms e).2 f), ?_⟩
  intro e g loss good
  have seen := regard e g loss good
  exact ⟨(forms e).1 seen, provokes e seen⟩

/-- John of Damascus includes someone who believes that a wrong has occurred.
An instance of mistaken appraisal defeats an inference to an actual injury or to actual contempt. -/
theorem sorrow_and_the_desire_for_redress_can_follow_an_estimated_injury_even_when_no_slight_occurred
    {E : Type} (wrong believes grieves redress actualContempt : E → Prop)
    (account : ∀ e, wrong e ∨ believes e → grieves e)
    (movement : ∀ e, grieves e → believes e → redress e) (e : E)
    (error : believes e ∧ ¬ wrong e ∧ ¬ actualContempt e) :
    grieves e ∧ redress e ∧ ¬ (∀ x, redress x → wrong x) ∧ ¬ (∀ x, redress x → actualContempt x) := by
  have sorrow := account e (Or.inr error.1)
  have seeks := movement e sorrow error.1
  exact ⟨sorrow, seeks, fun h => error.2.1 (h e seeks), fun h => error.2.2 (h e seeks)⟩

/-- The wounded animal pursues a natural excellence. An impulse to defend it is possible
without understanding honor under the description of honor or giving oneself a rational command. -/
theorem the_wounded_animal_can_defend_a_natural_excellence_without_a_conception_of_honor
    {A : Type} (animal person : A) (impulse natural selfOrders commands : A → Prop)
    (seeksExcellence wounded fights knowsHonor : A → Prop)
    (instinct : natural animal ∧ impulse animal ∧ ¬ selfOrders animal)
    (human : impulse person ∧ selfOrders person ∧ commands person) (proper : ∀ x, commands x → selfOrders x)
    (aim : seeksExcellence animal) (wound : wounded animal)
    (defense : ∀ x, seeksExcellence x → wounded x → fights x) (honor : ¬ knowsHonor animal) :
    fights animal ∧ ¬ knowsHonor animal ∧ ¬ commands animal ∧ ¬ (∀ x, fights x → knowsHonor x) := by
  have motion := JudgingCommandingAndMovingToAct.impulse_to_action_can_follow_natural_instinct_or_a_rational_order
    animal person impulse natural selfOrders commands instinct human proper
  have resists := defense animal aim wound
  exact ⟨resists, honor, motion.1.2.1, fun h => honor (h animal resists)⟩

/-- Obstruction without advantage to oneself is the third reply's diagnostic case.
A profitable obstruction remains an obstruction and need not carry the same sign of indifference to friendship. -/
theorem four_outward_occasions_can_signify_disregard_under_different_conditions
    {E : Type} (forgets heedlessNews rejoices blocks gains looksLikeDisregard : E → Prop)
    (memory : ∀ e, forgets e → looksLikeDisregard e)
    (tidings : ∀ e, heedlessNews e → looksLikeDisregard e)
    (misfortune : ∀ e, rejoices e → looksLikeDisregard e)
    (friendship : ∀ e, blocks e → ¬ gains e → looksLikeDisregard e)
    (rival : E) (business : blocks rival ∧ gains rival ∧ ¬ looksLikeDisregard rival) :
    (∀ e, forgets e ∨ heedlessNews e ∨ rejoices e ∨ (blocks e ∧ ¬ gains e) → looksLikeDisregard e) ∧
    ¬ (∀ e, blocks e → looksLikeDisregard e) := by
  refine ⟨?_, fun h => business.2.2 (h rival business.1)⟩
  intro e sign
  rcases sign with f | n | j | ⟨b, ng⟩
  · exact memory e f
  · exact tidings e n
  · exact misfortune e j
  · exact friendship e b ng

/-- A material injury is common to the cases in the first objection. In a controlled
comparison, deliberate contempt aggravates the perceived wrong where a mitigating explanation reduces it. -/
theorem an_equal_material_loss_can_be_judged_more_grievous_when_it_is_ascribed_to_contempt
    {E G : Type} (loss : E → G) (grievance : E → Nat) (deliberate mitigated : E → Prop)
    (estimate : ∀ a b, loss a = loss b → deliberate a → mitigated b → grievance b < grievance a)
    (slight mistake : E) (same : loss slight = loss mistake) (intent : deliberate slight)
    (excuse : mitigated mistake) :
    grievance mistake < grievance slight ∧
    ¬ (∀ a b, loss a = loss b → grievance a = grievance b) := by
  have less := estimate slight mistake same intent excuse
  exact ⟨less, fun h => Nat.ne_of_lt less (h mistake slight same.symm)⟩

/-- The first reduction works through an interpretation of the cause of injury.
Considering the same occurrence under a deliberate and an excusing description changes
what is imputable to its author and can give a reason for pardon. -/
theorem revising_an_attribution_of_deliberate_contempt_can_reduce_anger_and_supply_a_reason_for_pardon
    {E G : Type} (loss : E → G) (grievance : E → Nat)
    (judgesChosen seesContempt excuses hasGroundToPardon : E → Prop)
    (readsMotive : ∀ e, judgesChosen e → seesContempt e)
    (mercy : ∀ e, excuses e → hasGroundToPardon e)
    (estimate : ∀ a b, loss a = loss b → seesContempt a → excuses b → grievance b < grievance a)
    (first revised : E) (same : loss first = loss revised)
    (choice : judgesChosen first) (excuse : excuses revised) :
    seesContempt first ∧ hasGroundToPardon revised ∧ grievance revised < grievance first ∧
    ¬ (∀ a b, loss a = loss b → grievance a = grievance b) := by
  have slight := readsMotive first choice
  have difference := an_equal_material_loss_can_be_judged_more_grievous_when_it_is_ascribed_to_contempt
    loss grievance seesContempt excuses estimate first revised same slight excuse
  exact ⟨slight, mercy revised excuse, difference⟩

end Aquinas.WhyAnInjuryCanAppearToExpressContempt
