theory Aquinas_ParticipationSenseAndTheAgentThatMakesAPotentialObjectIntelligible
  imports Aquinas_TheDiagonalInTheMenoAndTheAcquisitionOfIntelligibleForms
begin

lemma tracing_participated_intelligibility_to_a_first_principle_does_not_make_that_principle_its_immediate_source_in_every_instance:
  fixes origin intermediary learner :: "'source"
    and transmits depends :: "'source \<Rightarrow> 'source \<Rightarrow> bool"
  assumes "transmits origin intermediary \<and> transmits intermediary learner"
    "\<forall> x y z. transmits x y \<longrightarrow> transmits y z \<longrightarrow> depends z x"
    "\<not> transmits origin learner"
  shows "(depends learner origin \<and> \<not> transmits origin learner) \<and> \<not> (\<forall> x y. depends y x \<longrightarrow> transmits x y)"
  using assms by blast

lemma the_actual_visibility_of_an_external_body_does_not_make_its_universal_form_already_actually_understood:
  fixes colour :: "'object"
    and actualSensible potentiallyIntelligible actualIntelligible :: "'object \<Rightarrow> bool"
  assumes "actualSensible colour"
    "potentiallyIntelligible colour"
    "\<not> actualIntelligible colour"
  shows "(actualSensible colour \<and> potentiallyIntelligible colour) \<and> \<not> (\<forall> x. actualSensible x \<longrightarrow> actualIntelligible x)"
  using assms by blast

lemma requiring_an_actual_cause_for_each_new_act_does_not_make_each_proximate_cause_perpetually_active:
  fixes agent :: "'agent"
    and earlier now :: "'time"
    and active causes :: "'agent \<Rightarrow> 'time \<Rightarrow> bool"
  assumes "causes agent now"
    "\<forall> a t. causes a t \<longrightarrow> active a t"
    "\<not> active agent earlier"
  shows "(active agent now \<and> earlier \<noteq> now) \<and> \<not> (\<forall> a t. causes a t \<longrightarrow> (\<forall> s. active a s))"
  using assms by blast

lemma the_loss_of_a_specific_sense_counters_an_account_of_every_incoming_species_entirely_independent_of_that_sense:
  fixes learner :: "'learner"
    and colour :: "'content"
    and channelOpen :: "'learner \<Rightarrow> bool"
    and acquainted :: "'learner \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "channelOpen learner"
    "\<not> acquainted learner colour"
  shows "\<not> (\<forall> p. channelOpen p \<longrightarrow> acquainted p colour) \<and> (\<exists> p. channelOpen p \<and> \<not> acquainted p colour)"
  using assms by blast

lemma participating_in_the_same_model_can_explain_being_a_stone_in_one_recipient_and_knowing_it_in_another:
  fixes matter soul :: "'subject"
    and participates isStone knowsStone :: "'subject \<Rightarrow> bool"
  assumes "participates matter \<and> participates soul"
    "isStone matter \<and> \<not> knowsStone matter"
    "knowsStone soul \<and> \<not> isStone soul"
  shows "matter \<noteq> soul \<and> \<not> (\<forall> x. participates x \<longrightarrow> isStone x) \<and> \<not> (\<forall> x. participates x \<longrightarrow> knowsStone x)"
  using assms by blast

lemma a_form_in_an_active_intellect_and_a_separately_subsisting_form_have_different_conditions_for_existing:
  fixes form :: "'form"
    and source :: "'subject"
    and depends :: "'form \<Rightarrow> 'subject \<Rightarrow> bool"
    and selfSubsists transmittedToMatter transmittedToMind :: "'form \<Rightarrow> bool"
  assumes "depends form source"
    "\<forall> f p. depends f p \<longrightarrow> \<not> selfSubsists f"
    "transmittedToMatter form \<and> transmittedToMind form"
  shows "(transmittedToMatter form \<and> transmittedToMind form \<and> \<not> selfSubsists form) \<and> \<not> (\<forall> f. transmittedToMatter f \<longrightarrow> transmittedToMind f \<longrightarrow> selfSubsists f)"
  using assms by blast

lemma renewed_access_to_an_intelligible_after_learning_differs_from_both_continuous_actual_contemplation_and_starting_over:
  fixes novice distracted returning :: "'stage"
    and ready attends receives :: "'stage \<Rightarrow> bool"
  assumes "\<not> ready novice"
    "ready distracted \<and> \<not> attends distracted"
    "ready returning \<and> attends returning"
    "\<forall> s. receives s \<longleftrightarrow> ready s \<and> attends s"
  shows "(ready distracted \<and> \<not> receives distracted) \<and> receives returning \<and> novice \<noteq> distracted \<and> \<not> (\<forall> s. ready s \<longrightarrow> receives s)"
  using assms by blast

lemma an_embodiment_which_only_creates_and_removes_its_own_obstruction_does_not_yet_explain_its_positive_purpose:
  fixes prior asleep awakened :: "'stage"
    and obstructed accessible :: "'stage \<Rightarrow> bool"
  assumes "\<not> obstructed prior \<and> obstructed asleep \<and> \<not> obstructed awakened"
    "\<forall> s. accessible s \<longleftrightarrow> \<not> obstructed s"
  shows "(accessible prior \<and> \<not> accessible asleep \<and> accessible awakened) \<and> \<not> (accessible awakened \<and> \<not> accessible prior)"
  using assms by blast

lemma a_sense_that_only_prompts_attention_could_be_replaced_if_another_prompt_opens_the_same_content_independently:
  fixes learner :: "'learner"
    and colour :: "'content"
    and turns receives :: "'learner \<Rightarrow> 'content \<Rightarrow> bool"
    and otherSense :: "'learner \<Rightarrow> bool"
    and sufficient :: "bool"
  assumes "otherSense learner"
    "\<forall> x f. sufficient \<longrightarrow> otherSense x \<longrightarrow> turns x f"
    "\<forall> x f. turns x f \<longrightarrow> receives x f"
    "\<not> receives learner colour"
  shows "\<not> sufficient \<and> \<not> turns learner colour \<and> (\<exists> p. otherSense p \<and> \<not> receives p colour)"
  proof -
  note h = a_separate_source_alone_cannot_explain_sense_specific_dependence[where learner=learner and color=colour and turnsToSource=turns and receives=receives and otherSenseCalls=otherSense and directInflux=sufficient, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_first_intelligible_principle_can_explain_knowledge_through_the_material_forms_from_which_the_learner_gathers_it:
  fixes god form learner :: "'cause"
    and derivesFrom :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
    and ultimatelyFrom :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes "derivesFrom learner form \<and> derivesFrom form god"
    "\<forall> x y z. derivesFrom x y \<longrightarrow> derivesFrom y z \<longrightarrow> ultimatelyFrom x z"
    "form \<noteq> god"
  shows "(derivesFrom learner form \<and> ultimatelyFrom learner god) \<and> (\<exists> c. derivesFrom learner c \<and> c \<noteq> god)"
  using assms by blast

lemma the_agent_needed_for_an_intelligible_in_act_does_not_follow_from_a_parallel_rule_for_a_sensible_in_act:
  fixes prior after :: "'stage"
    and sensible intelligible :: "'stage \<Rightarrow> bool"
  assumes "sensible prior \<and> sensible after"
    "\<not> intelligible prior \<and> intelligible after"
  shows "(sensible prior \<and> \<not> intelligible prior) \<and> (sensible after \<and> intelligible after) \<and> prior \<noteq> after"
  using assms by blast

lemma an_intrinsic_agent_of_abstraction_is_compatible_with_a_remoter_source_of_its_light:
  fixes human higher :: "'agent"
    and abstraction :: "'act"
    and performs intrinsic :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
    and participates :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "performs human abstraction"
    "\<forall> x a. performs x a \<longrightarrow> intrinsic x a"
    "participates human higher"
    "human \<noteq> higher"
  shows "(intrinsic human abstraction \<and> participates human higher) \<and> \<not> (\<forall> x y. participates x y \<longrightarrow> intrinsic x abstraction \<longrightarrow> x = y)"
  proof -
  note h = participated_intellectual_light_is_intrinsic_to_the_soul[where human=human and divine=higher and abstraction=abstraction and personallyPerforms=performs and intrinsicPower=intrinsic and participates=participates, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

end
