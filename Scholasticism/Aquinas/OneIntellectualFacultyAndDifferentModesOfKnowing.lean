import Scholasticism.Aquinas.AngelicKnowledge
import Scholasticism.Aquinas.TheFirstDisorderAndTheBeliefInLeniency

namespace Aquinas.OneIntellectualFacultyAndDifferentModesOfKnowing

/-- I-II.89.4, arg. 1. Gregory reads the command to preach to every creature in Mark 16:15. Human beings share understanding with angels. A further premise must transfer the relevant moral possibility. -/
theorem gregorys_common_predicate_of_understanding_entails_a_shared_capacity_for_lesser_fault_only_with_a_transfer_rule
    {P : Type}
    (human angel : P)
    (understands canErrLightly : P → Prop)
    (gregory : understands human ∧ understands angel)
    (humanCase : canErrLightly human)
    (analogy : ∀ p q, understands p → understands q → canErrLightly p → canErrLightly q) :
    canErrLightly angel := analogy _ _ gregory.1 gregory.2 humanCase

/-- I-II.89.4, ad 1. Aquinas appeals to the distinction between the faculty and its mode. Apply the Prima’s consequence for a conclusion seen in its principle, alongside a human who learns it in sequence. -/
theorem a_human_and_an_angel_can_share_intellection_while_differing_on_the_need_to_acquire_a_conclusion_by_discourse
    {C : Type}
    (result : C)
    (follows seen later humanLater : C → Prop)
    (entailed : follows result)
    (insight : ∀ c, follows c → seen c)
    (immediate : ∀ c, seen c → ¬ later c)
    (learner : humanLater result) :
    (seen result ∧ ¬ later result ∧ humanLater result) ∧ ¬ (∀ c, humanLater c → later c) := by
  have n := Aquinas.Prima.principles_contain_conclusions_without_acquisition_by_discourse C follows seen later insight immediate result entailed
  exact ⟨⟨insight _ entailed,n,learner⟩,fun h => n (h _ learner)⟩

/-- I-II.89.4, arg. 2. The objection invokes an unrestricted greater-to-lesser rule on possible choices. -/
theorem a_greater_power_to_prefer_a_created_good_gives_the_lesser_disordered_case_only_if_the_options_are_downward_closed
    {K : Type}
    (inversion lesser : K)
    (below : K → K → Prop)
    (possible : K → Prop)
    (fallen : possible inversion)
    (order : below lesser inversion)
    (closure : ∀ a b, possible b → below a b → possible a) :
    possible lesser := closure _ _ fallen order

/-- I-II.89.4, ad 2. The description of the act as about a lesser good leaves open which final order directs it. Isolated failure about means presupposes neither governing end. -/
theorem an_angelic_choice_of_a_lesser_good_in_its_order_to_an_end_either_refers_it_to_the_due_end_or_to_a_disordered_one
    {A : Type}
    (choice : A)
    (refersRight refersWrong isolated : A → Prop)
    (division : refersRight choice ∨ refersWrong choice)
    (independence : ∀ a, isolated a → ¬ refersRight a ∧ ¬ refersWrong a) :
    ¬ isolated choice := fun h => division.elim (independence _ h).1 (independence _ h).2

/-- I-II.89.4, arg. 3. The objection requires that the agent’s further intention add no new moral description. -/
theorem a_light_outward_object_remains_light_for_every_agent_if_only_a_special_prohibition_can_change_its_imputation
    {A : Type}
    (jest : A)
    (lightObject speciallyForbidden lightChoice : A → Prop)
    (object : lightObject jest)
    (permission : ¬ speciallyForbidden jest)
    (assumptionOfObjection : ∀ a, lightObject a → ¬ speciallyForbidden a → lightChoice a) :
    lightChoice jest := assumptionOfObjection _ object permission

/-- I-II.89.4, ad 3. Aquinas assigns the classification to the end governing the fallen angel’s deliberate choice. The outward description supplies no contrary inference. -/
theorem the_apparent_lightness_of_an_outward_jest_cannot_determine_its_gravity_when_the_end_intended_is_grave
    {A : Type}
    (jest : A)
    (lightObject graveEnd graveChoice : A → Prop)
    (object : lightObject jest)
    (intent : graveEnd jest)
    (endDetermines : ∀ a, graveEnd a → graveChoice a) :
    (lightObject jest ∧ graveChoice jest) ∧ ¬ (∀ a, lightObject a → ¬ graveChoice a) := by
  have g := endDetermines _ intent
  exact ⟨⟨object,g⟩,fun h => h _ object g⟩

/-- I-II.89.4, s. c.. The counterargument carries the preceding result to a more integrated mode of choice. -/
theorem the_comparison_with_original_harmony_applies_only_on_the_assumption_that_the_angelic_order_is_at_least_as_firm
    {P : Type}
    (human angel : P)
    (lessFirm : P → P → Prop)
    (canHaveIsolatedFault : P → Prop)
    (comparison : lessFirm human angel)
    (exclusion : ¬ canHaveIsolatedFault human)
    (transfer : ∀ p q, lessFirm p q → canHaveIsolatedFault q → canHaveIsolatedFault p) :
    ¬ canHaveIsolatedFault angel := fun h => exclusion (transfer _ _ comparison h)

/-- I-II.89.4, co.. The main conclusion explicitly limits what the fallen angel does under its own choice. The natural appetite for a good supplies a distinct predicate. -/
theorem a_governing_end_excludes_an_isolated_lesser_disorder_in_angelic_choice_without_reclassifying_natural_appetite_as_choice
    {A : Type}
    (choice naturalMotion : A)
    (charitable averted light chosen natural : A → Prop)
    (ends : charitable choice ∨ averted choice)
    (order : ∀ a, charitable a → ¬ light a)
    (aversion : ∀ a, averted a → ¬ light a)
    (will : chosen choice)
    (appetite : natural naturalMotion ∧ ¬ chosen naturalMotion) :
    (chosen choice ∧ ¬ light choice) ∧ (natural naturalMotion ∧ ¬ chosen naturalMotion) ∧ choice ≠ naturalMotion := by
  have n := Aquinas.MoralVenialEffects.the_fixed_angelic_end_precludes_a_merely_venial_choice charitable averted light choice ends order aversion
  exact ⟨⟨will,n⟩,appetite,fun eq => appetite.2 (eq ▸ will)⟩

end Aquinas.OneIntellectualFacultyAndDifferentModesOfKnowing
