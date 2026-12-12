import Scholasticism.Aquinas.TheDiagonalInTheMenoAndTheAcquisitionOfIntelligibleForms

namespace Aquinas.Prima

/-- ST I. 84.4, arg. 1 Participation and the fire analogy. -/
theorem tracing_participated_intelligibility_to_a_first_principle_does_not_make_that_principle_its_immediate_source_in_every_instance
    (Source : Type)
    (origin intermediary learner : Source)
    (transmits depends : Source → Source → Prop)
    (chain : transmits origin intermediary ∧ transmits intermediary learner)
    (extended : ∀ x y z, transmits x y → transmits y z → depends z x)
    (mediated : ¬ transmits origin learner)
    : (depends learner origin ∧ ¬ transmits origin learner) ∧ ¬ (∀ x y, depends y x → transmits x y) := by
  have d := extended _ _ _ chain.1 chain.2
  exact ⟨⟨d,mediated⟩,fun all => mediated (all _ _ d)⟩

/-- ST I. 84.4, arg. 2 Limits of the analogy with sense. -/
theorem the_actual_visibility_of_an_external_body_does_not_make_its_universal_form_already_actually_understood
    (Object : Type)
    (colour : Object)
    (actualSensible potentiallyIntelligible actualIntelligible : Object → Prop)
    (external : actualSensible colour)
    (possible : potentiallyIntelligible colour)
    (prior : ¬ actualIntelligible colour)
    : (actualSensible colour ∧ potentiallyIntelligible colour) ∧ ¬ (∀ x, actualSensible x → actualIntelligible x) := by
  exact ⟨⟨external,possible⟩,fun all => prior (all _ external)⟩

/-- ST I. 84.4, arg. 3 What the potency-to-act rule supplies. -/
theorem requiring_an_actual_cause_for_each_new_act_does_not_make_each_proximate_cause_perpetually_active
    (Agent Time : Type)
    (agent : Agent)
    (earlier now : Time)
    (active causes : Agent → Time → Prop)
    (effect : causes agent now)
    (actuality : ∀ a t, causes a t → active a t)
    (otherTime : ¬ active agent earlier)
    : (active agent now ∧ earlier ≠ now) ∧ ¬ (∀ a t, causes a t → (∀ s, active a s)) := by
  have h := actuality _ _ effect
  exact ⟨⟨h,fun e => otherTime (e.symm ▸ h)⟩,fun all => otherTime (all _ _ effect earlier)⟩

/-- ST I. 84.4, s. c. A sense-specific restriction. -/
theorem the_loss_of_a_specific_sense_counters_an_account_of_every_incoming_species_entirely_independent_of_that_sense
    (Learner Content : Type)
    (learner : Learner)
    (colour : Content)
    (channelOpen : Learner → Prop)
    (acquainted : Learner → Content → Prop)
    (openRoute : channelOpen learner)
    (missing : ¬ acquainted learner colour)
    : ¬ (∀ p, channelOpen p → acquainted p colour) ∧ (∃ p, channelOpen p ∧ ¬ acquainted p colour) := by
  exact ⟨fun all => missing (all _ openRoute),⟨learner,openRoute,missing⟩⟩

/-- ST I. 84.4, co. Two recipients in the Platonic account. -/
theorem participating_in_the_same_model_can_explain_being_a_stone_in_one_recipient_and_knowing_it_in_another
    (Subject : Type)
    (matter soul : Subject)
    (participates isStone knowsStone : Subject → Prop)
    (recipients : participates matter ∧ participates soul)
    (formation : isStone matter ∧ ¬ knowsStone matter)
    (cognition : knowsStone soul ∧ ¬ isStone soul)
    : matter ≠ soul ∧ ¬ (∀ x, participates x → isStone x) ∧ ¬ (∀ x, participates x → knowsStone x) := by
  exact ⟨fun e => cognition.2 (e ▸ formation.1),fun all => cognition.2 (all _ recipients.2),fun all => formation.2 (all _ recipients.1)⟩

/-- ST I. 84.4, co. The two explanations compared. -/
theorem a_form_in_an_active_intellect_and_a_separately_subsisting_form_have_different_conditions_for_existing
    (Form Subject : Type)
    (form : Form)
    (source : Subject)
    (depends : Form → Subject → Prop)
    (selfSubsists transmittedToMatter transmittedToMind : Form → Prop)
    (seat : depends form source)
    (dependent : ∀ f p, depends f p → ¬ selfSubsists f)
    (produces : transmittedToMatter form ∧ transmittedToMind form)
    : (transmittedToMatter form ∧ transmittedToMind form ∧ ¬ selfSubsists form) ∧ ¬ (∀ f, transmittedToMatter f → transmittedToMind f → selfSubsists f) := by
  have n := dependent _ _ seat
  exact ⟨⟨produces.1,produces.2,n⟩,fun all => n (all _ produces.1 produces.2)⟩

/-- ST I. 84.4, co. What remains after learning in Avicenna. -/
theorem renewed_access_to_an_intelligible_after_learning_differs_from_both_continuous_actual_contemplation_and_starting_over
    (Stage : Type)
    (novice distracted returning : Stage)
    (ready attends receives : Stage → Prop)
    (noviceCase : ¬ ready novice)
    (intermediate : ready distracted ∧ ¬ attends distracted)
    (occasion : ready returning ∧ attends returning)
    (influx : ∀ s, receives s ↔ ready s ∧ attends s)
    : (ready distracted ∧ ¬ receives distracted) ∧ receives returning ∧ novice ≠ distracted ∧ ¬ (∀ s, ready s → receives s) := by
  have n := fun h => intermediate.2 ((influx _).1 h).2
  exact ⟨⟨intermediate.1,n⟩,(influx _).2 occasion,fun e => noviceCase (e.symm ▸ intermediate.1),fun all => n (all _ intermediate.1)⟩

/-- ST I. 84.4, co. The proposed bodily awakening. -/
theorem an_embodiment_which_only_creates_and_removes_its_own_obstruction_does_not_yet_explain_its_positive_purpose
    (Stage : Type)
    (prior asleep awakened : Stage)
    (obstructed accessible : Stage → Prop)
    (states : ¬ obstructed prior ∧ obstructed asleep ∧ ¬ obstructed awakened)
    (account : ∀ s, accessible s ↔ ¬ obstructed s)
    : (accessible prior ∧ ¬ accessible asleep ∧ accessible awakened) ∧ ¬ (accessible awakened ∧ ¬ accessible prior) := by
  have p := (account _).2 states.1
  have a := (account _).2 states.2.2
  have n := fun h => (account _).1 h states.2.1
  exact ⟨⟨p,n,a⟩,fun h => h.2 p⟩

/-- ST I. 84.4, co. Aquinas’s test for Avicenna’s proposed prompting. -/
theorem a_sense_that_only_prompts_attention_could_be_replaced_if_another_prompt_opens_the_same_content_independently
    (Learner Content : Type)
    (learner : Learner)
    (colour : Content)
    (turns receives : Learner → Content → Prop)
    (otherSense : Learner → Prop)
    (sufficient : Prop)
    (prompt : otherSense learner)
    (access : ∀ x f, sufficient → otherSense x → turns x f)
    (channel : ∀ x f, turns x f → receives x f)
    (missing : ¬ receives learner colour)
    : ¬ sufficient ∧ ¬ turns learner colour ∧ (∃ p, otherSense p ∧ ¬ receives p colour) := by
  have n := a_separate_source_alone_cannot_explain_sense_specific_dependence Learner Content learner colour turns receives otherSense sufficient prompt access channel missing
  exact ⟨n,fun h => missing (channel _ _ h),⟨learner,prompt,missing⟩⟩

/-- ST I. 84.4, ad 1 God as first cause through sensible forms. -/
theorem a_first_intelligible_principle_can_explain_knowledge_through_the_material_forms_from_which_the_learner_gathers_it
    (Cause : Type)
    (god form learner : Cause)
    (derivesFrom : Cause → Cause → Prop)
    (ultimatelyFrom : Cause → Cause → Prop)
    (mediate : derivesFrom learner form ∧ derivesFrom form god)
    (orderRule : ∀ x y z, derivesFrom x y → derivesFrom y z → ultimatelyFrom x z)
    (different : form ≠ god)
    : (derivesFrom learner form ∧ ultimatelyFrom learner god) ∧ (∃ c, derivesFrom learner c ∧ c ≠ god) := by
  exact ⟨⟨mediate.1,orderRule _ _ _ mediate.1 mediate.2⟩,⟨form,mediate.1,different⟩⟩

/-- ST I. 84.4, ad 2 Material form under two descriptions. -/
theorem the_agent_needed_for_an_intelligible_in_act_does_not_follow_from_a_parallel_rule_for_a_sensible_in_act
    (Stage : Type)
    (prior after : Stage)
    (sensible intelligible : Stage → Prop)
    (external : sensible prior ∧ sensible after)
    (abstraction : ¬ intelligible prior ∧ intelligible after)
    : (sensible prior ∧ ¬ intelligible prior) ∧ (sensible after ∧ intelligible after) ∧ prior ≠ after := by
  exact ⟨⟨external.1,abstraction.1⟩,⟨external.2,abstraction.2⟩,fun e => abstraction.1 (e.symm ▸ abstraction.2)⟩

/-- ST I. 84.4, ad 3 The force of perhaps in the final reply. -/
theorem an_intrinsic_agent_of_abstraction_is_compatible_with_a_remoter_source_of_its_light
    (Agent Act : Type)
    (human higher : Agent)
    (abstraction : Act)
    (performs intrinsic : Agent → Act → Prop)
    (participates : Agent → Agent → Prop)
    (experience : performs human abstraction)
    (actRule : ∀ x a, performs x a → intrinsic x a)
    (illumination : participates human higher)
    (distinction : human ≠ higher)
    : (intrinsic human abstraction ∧ participates human higher) ∧ ¬ (∀ x y, participates x y → intrinsic x abstraction → x = y) := by
  have h := participated_intellectual_light_is_intrinsic_to_the_soul Agent Act human higher abstraction performs intrinsic participates experience actRule illumination
  exact ⟨h,fun all => distinction (all _ _ h.2 h.1)⟩

end Aquinas.Prima
