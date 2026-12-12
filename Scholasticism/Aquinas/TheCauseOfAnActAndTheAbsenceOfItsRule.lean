import Scholasticism.Aquinas.MoralSinCauses
import Scholasticism.Aquinas.TheGoodAgentTheDefectiveActAndTheIncidentalEffect
import Scholasticism.Aquinas.TheMeasureOfDeliberationAndTheRevealedResurrection

namespace Aquinas.TheCauseOfAnActAndTheAbsenceOfItsRule

/-- I-II.75.1, arg. 1. The appeal to Dionysius requires the exclusion of every kind of cause of evil and a transfer from the disorder to the deed that bears it. -/
theorem denying_a_cause_to_the_evil_of_fault_excludes_a_cause_of_the_act_only_if_every_explanation_of_the_act_is_an_explanation_of_its_evil_as_such
    {C : Type}
    (explainsDeed explainsEvil : C → Prop)
    (privation : ∀ c, ¬ explainsEvil c)
    (transfer : ∀ c, explainsDeed c → explainsEvil c) :
    ¬ (∃ c, explainsDeed c) := fun ⟨c,h⟩ => privation c (transfer c h)

/-- I-II.75.1, ad 1. The reply reads sin as the act bearing a privation. It applies the two senses of explanatory cause established in the body of the article. -/
theorem attributing_the_positive_act_and_its_disorder_to_different_respects_explains_how_the_composite_can_have_a_cause
    {A : Type}
    (choice : A)
    (chosenGood lacksRule positive disordered aimsAtDisorder : A → Prop)
    (objectOfWill : chosenGood choice)
    (defect : lacksRule choice)
    (aim : ¬ aimsAtDisorder choice)
    (actual : ∀ x, chosenGood x → positive x)
    (due : ∀ x, positive x → lacksRule x → disordered x) :
    (positive choice ∧ disordered choice) ∧ ¬ (∀ a, positive a → disordered a → aimsAtDisorder a) := by
  have h := Aquinas.MoralSinCauses.a_positive_act_and_its_disorder_have_different_causal_accounts chosenGood lacksRule positive disordered aimsAtDisorder choice objectOfWill defect aim actual due
  exact ⟨⟨h.1,h.2.1⟩,fun all => h.2.2 (all _ h.1 h.2.1)⟩

/-- I-II.75.1, arg. 2. The objection combines its definition of cause with an incompatibility between voluntary fault and a necessitated occurrence. -/
theorem the_necessitarian_definition_of_cause_would_make_a_voluntary_fault_causeless
    {A : Type}
    (fault : A)
    (voluntary caused necessitated : A → Prop)
    (willing : voluntary fault)
    (necessity : ∀ a, caused a → necessitated a)
    (liberty : ∀ a, voluntary a → ¬ necessitated a) :
    ¬ caused fault := fun h => liberty _ willing (necessity _ h)

/-- I-II.75.1, ad 2. The qualification that the sufficient cause be unimpeded limits the consequence. Two cases distinguish being a cause from unqualified necessitation. -/
theorem a_cause_blocked_in_one_case_and_unimpeded_in_another_does_not_guarantee_its_effect_wherever_it_is_present
    {A : Type}
    (blocked openCase : A)
    (causePresent impeded occurs : A → Prop)
    (circumstances : (causePresent blocked ∧ impeded blocked) ∧ (causePresent openCase ∧ ¬ impeded openCase))
    (prevents : ∀ a, impeded a → ¬ occurs a)
    (unimpeded : ∀ a, causePresent a → ¬ impeded a → occurs a) :
    (¬ occurs blocked ∧ occurs openCase) ∧ ¬ (∀ a, causePresent a → occurs a) := by
  have n := prevents _ circumstances.1.2
  exact ⟨⟨n,unimpeded _ circumstances.2.1 circumstances.2.2⟩,fun all => n (all _ circumstances.1.1)⟩

/-- I-II.75.1, arg. 3. The objection denies agency to the good by Matthew 7, to penal evil by posteriority and to an antecedent fault on pain of failing to explain the first one. -/
theorem the_tree_and_fruit_objection_excludes_every_first_cause_of_fault_if_the_good_and_both_kinds_of_evil_are_all_excluded
    {C : Type}
    (good penalty previousFault causesFirst : C → Prop)
    (division : ∀ c, good c ∨ penalty c ∨ previousFault c)
    (goodTree : ∀ c, good c → ¬ causesFirst c)
    (posterior : ∀ c, penalty c → ¬ causesFirst c)
    (firstness : ∀ c, previousFault c → ¬ causesFirst c) :
    ¬ (∃ c, causesFirst c) := by
  rintro ⟨c,h⟩
  rcases division c with hg | hp | hf
  · exact goodTree _ hg h
  · exact posterior _ hp h
  · exact firstness _ hf h

/-- I-II.75.1, ad 3. Nonapplication considered before action is neither fault nor punishment merely by itself. A good capacity can therefore explain a first disordered choice without assuming a preceding offense. -/
theorem a_first_choice_without_the_rule_does_not_require_a_prior_fault_in_the_will_that_was_not_yet_acting
    {A : Type}
    (idle choice : A)
    (acts attends culpable punished : A → Prop)
    (occasions : ¬ acts idle ∧ acts choice)
    (missing : ¬ attends idle ∧ ¬ attends choice)
    (responsibility : ∀ t, culpable t ↔ acts t ∧ ¬ attends t)
    (noPenalty : ¬ punished idle) :
    ((¬ culpable idle ∧ ¬ punished idle) ∧ culpable choice) ∧ ¬ (∀ t, ¬ attends t → culpable t) := by
  have r := Aquinas.Prima.failure_to_consider_a_rule_can_precede_action_without_itself_constituting_the_fault_of_acting_without_the_rule A idle choice acts attends culpable occasions missing responsibility
  exact ⟨⟨⟨r.1.1,noPenalty⟩,r.1.2⟩,r.2.2⟩

/-- I-II.75.1, s. c.. Aquinas infers a cause for the fault insofar as it is something done. His Job commentary distinguishes this first causal premise from Eliphaz’s further identification of sin as the only possible explanation of adversity. -/
theorem the_general_causal_premise_in_eliphazs_speech_applies_to_sin_as_something_done_but_does_not_identify_the_cause_of_a_sufferers_adversity
    {A C : Type}
    (fault adversity : A)
    (personalFault : C → Prop)
    (happens : A → Prop)
    (explains : C → A → Prop)
    (deed : happens fault)
    (trouble : happens adversity)
    (cause : ∀ a, happens a → ∃ c, explains c a)
    (alternative : ∀ c, explains c adversity → ¬ personalFault c) :
    (∃ c, explains c fault) ∧ (∃ c, explains c adversity ∧ ¬ personalFault c) ∧ ¬ (∀ a, happens a → ∃ c, explains c a ∧ personalFault c) := by
  obtain ⟨c,h⟩ := cause _ trouble
  refine ⟨cause _ deed,⟨c,h,alternative _ h⟩,?_⟩
  intro all
  obtain ⟨x,ex,offense⟩ := all adversity trouble
  exact alternative _ ex offense

/-- I-II.75.1, co.. The fire directly produces heat. The incompatible cold consequently ceases. An unruled choice similarly aims at a positive good, with the absence of its due moral order requiring its own explanation. -/
theorem the_intended_heat_and_incidental_loss_of_cold_supply_the_model_for_a_changeable_good_chosen_with_an_unintended_privation_of_order
    {K : Type}
    (fire heat lossOfCold : K)
    (induces aims entails : K → K → Prop)
    (goodChosen ruleMissing act disorder aimsAtDisorder : Prop)
    (fireEffect : induces fire heat ∧ aims fire heat)
    (incompatibility : entails heat lossOfCold)
    (incidental : ∀ x, ¬ aims x lossOfCold)
    (choice : goodChosen ∧ ruleMissing ∧ ¬ aimsAtDisorder)
    (production : goodChosen → act)
    (moral : act → ruleMissing → disorder) :
    ((∃ x f, induces x f ∧ aims x f ∧ entails f lossOfCold) ∧ heat ≠ lossOfCold) ∧ (act ∧ disorder ∧ ¬ aimsAtDisorder) := by
  have r := Aquinas.Prima.an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss K fire heat lossOfCold induces aims entails fireEffect incompatibility incidental
  have actual := production choice.1
  exact ⟨⟨r.1.1,r.2⟩,actual,moral actual choice.2.1,choice.2.2⟩

end Aquinas.TheCauseOfAnActAndTheAbsenceOfItsRule
