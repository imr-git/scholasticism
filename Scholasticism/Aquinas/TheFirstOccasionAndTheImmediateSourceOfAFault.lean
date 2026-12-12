import Scholasticism.Aquinas.ACommonOriginAndAParticularSuggestion
import Scholasticism.Aquinas.WhatAProbeRevealsAndToWhom

namespace Aquinas.Prima

/-- ST I. 114.3, arg. 1 The inventor and the individual act. -/
theorem attributing_the_invention_of_impurity_to_an_agent_does_not_identify_the_instigator_of_every_subsequent_act
    (Act Vice : Type)
    (instanceOf : Act → Vice)
    (devised : Vice → Prop)
    (prompted : Act → Prop)
    (later : Act)
    (origin : ∀ v, devised v)
    (independent : ¬ prompted later)
    : (devised (instanceOf later) ∧ ¬ prompted later) ∧ ¬ (∀ x, devised (instanceOf x) → prompted x) := by
  exact ⟨⟨origin _,independent⟩,fun all => independent (all _ (origin _))⟩

/-- ST I. 114.3, arg. 2 The sense of paternity in John. -/
theorem the_inference_from_the_title_child_to_a_present_suggestion_depends_on_taking_the_title_as_a_causal_description
    (Person : Type)
    (imitator : Person)
    (imitates calledChild prompted : Person → Prop)
    (witness : imitates imitator ∧ ¬ prompted imitator)
    (title : ∀ p, imitates p → calledChild p)
    : (calledChild imitator ∧ ¬ prompted imitator) ∧ ¬ (∀ p, calledChild p → prompted p) := by
  have h := title _ witness.1
  exact ⟨⟨h,witness.2⟩,fun law => witness.2 (law _ h)⟩

/-- ST I. 114.3, arg. 3 The proposed symmetry of two offices. -/
theorem the_necessity_of_help_for_every_meritorious_act_leaves_open_an_unassisted_failure_in_an_agent_assigned_a_guardian
    (Act : Type)
    (failure : Act)
    (earns helped sins urged : Act → Prop)
    (ministry : ∀ x, earns x → helped x)
    (failureOfRestraint : sins failure ∧ ¬ urged failure)
    : (∀ x, earns x → helped x) ∧ (∃ x, sins x ∧ ¬ urged x) ∧ ¬ (∀ x, sins x → urged x) := by
  exact ⟨ministry,⟨failure,failureOfRestraint⟩,fun rule => failureOfRestraint.2 (rule _ failureOfRestraint.1)⟩

/-- ST I. 114.3, s. c. A thought from one’s own choice. -/
theorem one_wrong_thought_arising_from_choice_suffices_to_refute_a_universal_about_the_personal_source_of_every_wrong_thought
    (Thought : Type)
    (thought : Thought)
    (bad personal suggested good aided : Thought → Prop)
    (gennadius : bad thought ∧ personal thought ∧ ¬ suggested thought)
    (divine : ∀ x, good x → aided x)
    : (∃ t, bad t ∧ personal t ∧ ¬ suggested t) ∧ ¬ (∀ t, bad t → suggested t) := by
  have h := Aquinas.ACommonOriginAndAParticularSuggestion.gennadiuss_case_of_a_wrong_thought_arising_from_ones_own_choice_excludes_universal_individual_demonic_instigation thought bad personal suggested good aided gennadius divine
  exact ⟨h.1,h.2.1⟩

/-- ST I. 114.3, co. The example of drying the wood. -/
theorem drying_the_wood_can_prepare_its_burning_without_being_the_act_that_sets_it_alight
    (Agent Material : Type)
    (dryer lighter : Agent)
    (wood : Material)
    (dries prepares ignites : Agent → Material → Prop)
    (burns : Material → Prop)
    (drying : dries dryer wood ∧ ¬ ignites dryer wood)
    (disposition : ∀ x m, dries x m → prepares x m)
    (lighting : ignites lighter wood)
    (outcome : ∀ x y m, prepares x m → ignites y m → burns m)
    : (prepares dryer wood ∧ burns wood ∧ dryer ≠ lighter) ∧ ¬ (∀ x m, prepares x m → ignites x m) := by
  have p := disposition _ _ drying.1
  exact ⟨⟨p,outcome _ _ _ p lighting,fun e => drying.2 (e ▸ lighting)⟩,fun law => drying.2 (law _ _ p)⟩

/-- ST I. 114.3, co. Origen’s counterfactual. -/
theorem a_new_suggestion_is_unnecessary_for_excess_even_though_the_appetite_is_shared_with_a_well_governed_act
    (Act : Type)
    (moderate excess : Act)
    (hungry governed disorder urged : Act → Prop)
    (appetite : hungry moderate ∧ hungry excess)
    (regulation : governed moderate ∧ ¬ governed excess)
    (criterion : ∀ x, disorder x ↔ ¬ governed x)
    (independent : ¬ urged excess)
    : (hungry moderate ∧ ¬ disorder moderate) ∧ (hungry excess ∧ disorder excess ∧ ¬ urged excess) ∧ moderate ≠ excess := by
  have h := Aquinas.ACommonOriginAndAParticularSuggestion.an_appetite_for_food_that_can_be_governed_or_exceed_its_measure_explains_how_a_particular_fault_can_arise_without_a_new_suggestion moderate excess hungry governed disorder urged appetite regulation criterion independent
  exact ⟨h.1,h.2.1,fun e => regulation.2 (e ▸ regulation.1)⟩

/-- ST I. 114.3, ad 1 Applying the two senses of cause. -/
theorem the_universal_about_an_inherited_proneness_survives_the_counterexample_to_universal_individual_instigation
    (Act : Type)
    (caseOfFailure : Act)
    (fault common urged : Act → Prop)
    (caseWitness : fault caseOfFailure ∧ ¬ urged caseOfFailure)
    (inheritance : ∀ x, fault x → common x)
    : (∀ x, fault x → common x) ∧ (common caseOfFailure ∧ ¬ urged caseOfFailure) ∧ ¬ (∀ x, common x → urged x) := by
  exact ⟨inheritance,Aquinas.ACommonOriginAndAParticularSuggestion.a_cause_of_the_common_proneness_can_be_related_to_every_fault_through_that_origin_without_giving_each_fault_its_own_suggestion caseOfFailure fault common urged caseWitness inheritance⟩

/-- ST I. 114.3, ad 2 Descent and imitation. -/
theorem descent_from_abraham_and_imitation_of_a_different_agent_can_be_predicated_of_the_same_person_under_different_respects
    (Person : Type)
    (speaker : Person)
    (ofAbraham followsOpponent calledChild urged : Person → Prop)
    (lineage : ofAbraham speaker)
    (action : followsOpponent speaker ∧ ¬ urged speaker)
    (sense : ∀ p, followsOpponent p → calledChild p)
    : (ofAbraham speaker ∧ calledChild speaker ∧ ¬ urged speaker) ∧ ¬ (∀ p, ofAbraham p → ¬ calledChild p) := by
  have c := sense _ action.1
  exact ⟨⟨lineage,c,action.2⟩,fun all => all _ lineage c⟩

/-- ST I. 114.3, ad 3 Quantifying over kinds and acts. -/
theorem a_prompted_instance_of_each_kind_of_fault_and_an_unprompted_instance_of_one_kind_are_compatible
    (Act Kind : Type)
    (own : Act)
    (kind : Act → Kind)
    (fault urged : Act → Prop)
    (personal : fault own ∧ ¬ urged own)
    (sometimes : ∀ k, ∃ x, fault x ∧ kind x = k ∧ urged x)
    : (∃ x, fault x ∧ kind x = kind own ∧ urged x ∧ x ≠ own) ∧ ¬ (∀ x, fault x → urged x) := by
  obtain ⟨x,hx,hk,hu⟩ := sometimes (kind own)
  exact ⟨⟨x,hx,hk,hu,fun e => personal.2 (e ▸ hu)⟩,fun all => personal.2 (all _ personal.1)⟩

end Aquinas.Prima
