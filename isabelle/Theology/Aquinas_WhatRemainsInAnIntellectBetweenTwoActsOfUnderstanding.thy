theory Aquinas_WhatRemainsInAnIntellectBetweenTwoActsOfUnderstanding
  imports Aquinas_OneSourceOfFirstPrinciplesAndManyPowersOfAbstraction
begin

datatype state_of_learning79 = BeforeLearning79 | Habitual79 | Considering79

fun has_intelligible_form79 :: "state_of_learning79 \<Rightarrow> bool" where
  "has_intelligible_form79 BeforeLearning79 = False"
| "has_intelligible_form79 Habitual79 = True"
| "has_intelligible_form79 Considering79 = True"

fun is_considering79 :: "state_of_learning79 \<Rightarrow> bool" where
  "is_considering79 BeforeLearning79 = False"
| "is_considering79 Habitual79 = False"
| "is_considering79 Considering79 = True"

fun is_able_to_resume79 :: "state_of_learning79 \<Rightarrow> bool" where
  "is_able_to_resume79 BeforeLearning79 = False"
| "is_able_to_resume79 Habitual79 = True"
| "is_able_to_resume79 Considering79 = True"

lemma the_memories_humans_share_with_animals_can_be_excluded_from_the_higher_part_without_settling_every_case_of_retention:
  fixes encounter retainedTeaching :: "'kind"
    and shared higher retention :: "'kind \<Rightarrow> bool"
  assumes "retention encounter \<and> shared encounter"
    "\<forall> x. shared x \<longrightarrow> \<not> higher x"
    "retention retainedTeaching \<and> higher retainedTeaching"
  shows "(\<not> higher encounter \<and> \<not> shared retainedTeaching) \<and> \<not> (\<forall> x. retention x \<longrightarrow> shared x)"
  using assms by blast

lemma a_past_sensible_as_such_has_a_determinate_time_and_so_falls_under_particular_apprehension:
  fixes event :: "'kind"
    and pastAsSuch dated particular sensory :: "'kind \<Rightarrow> bool"
  assumes "pastAsSuch event"
    "\<forall> x. pastAsSuch x \<longrightarrow> dated x"
    "\<forall> x. dated x \<longrightarrow> particular x"
    "\<forall> x. particular x \<longrightarrow> sensory x"
  shows "(dated event \<and> particular event \<and> sensory event) \<and> (\<forall> x. pastAsSuch x \<longrightarrow> sensory x)"
  using assms by blast

lemma equating_every_present_intelligible_species_with_an_act_of_thought_rules_out_unconsidered_retention:
  fixes present actualized thinking :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. present x \<longrightarrow> actualized x"
    "\<forall> x. actualized x \<longrightarrow> thinking x"
  shows "\<not> (\<exists> x. present x \<and> \<not> thinking x)"
  using assms by blast

lemma augustines_three_names_in_one_mind_include_memory_under_the_same_mental_bearer:
  fixes memory understanding will :: "'kind"
    and mind :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
    and inMind :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bearer memory = mind \<and> bearer understanding = mind \<and> bearer will = mind"
    "\<forall> k. inMind k (bearer k)"
  shows "(inMind memory mind \<and> inMind understanding mind \<and> inMind will mind) \<and> (\<exists> x. inMind memory x \<and> inMind understanding x)"
  using assms by metis

lemma avicenna_distinguishes_a_sensory_store_from_a_readiness_to_receive_an_intelligible_form_again:
  fixes form :: "'kind"
    and present thought practised ready :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. present x \<longrightarrow> thought x"
    "\<not> thought form"
    "practised form"
    "\<forall> x. practised x \<longrightarrow> ready x"
  shows "(ready form \<and> \<not> present form) \<and> \<not> (\<forall> x. ready x \<longrightarrow> present x)"
  using assms by blast

lemma avicenna_distinguishes_the_initial_acquisition_of_readiness_from_its_exercise_in_a_later_act:
  fixes untrained trained :: "'kind"
    and lacksSkill ready canReturn mustRelearn :: "'kind \<Rightarrow> bool"
  assumes "lacksSkill untrained"
    "\<forall> x. lacksSkill x \<longrightarrow> \<not> ready x"
    "ready trained"
    "\<forall> x. ready x \<longrightarrow> canReturn x"
    "\<forall> x. canReturn x \<longrightarrow> \<not> mustRelearn x"
  shows "(untrained \<noteq> trained \<and> canReturn trained \<and> \<not> mustRelearn trained) \<and> \<not> (\<forall> x. canReturn x \<longrightarrow> mustRelearn x)"
  using assms by metis

lemma an_acquired_disposition_can_enable_self_initiated_thought_while_the_learner_is_currently_inactive:
  fixes theoremKnown :: "'kind"
    and learned retained attends :: "'kind \<Rightarrow> bool"
    and memory :: "bool"
  assumes "learned theoremKnown"
    "\<not> attends theoremKnown"
    "\<forall> x. learned x \<longrightarrow> retained x"
    "(\<exists> x. retained x \<and> \<not> attends x) \<longrightarrow> memory"
  shows "(retained theoremKnown \<and> \<not> attends theoremKnown \<and> memory) \<and> \<not> (\<forall> x. retained x \<longrightarrow> attends x)"
  proof -
  have h: memory using intellectual_memory_as_retaining_an_unconsidered_species[where species=theoremKnown and learned=learned and retained=retained and considered=attends and memoryInBroadSense=memory] assms by blast
  show ?thesis using h assms by blast
qed

lemma the_stability_argument_needs_retention_to_follow_the_mode_of_the_receiver_under_both_proposed_origins_of_the_species:
  fixes matter intellect :: "'person"
    and fromSense fromAbove received :: "'kind \<Rightarrow> bool"
    and holdsAfter :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and atLeastAsStable :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "atLeastAsStable intellect matter"
    "\<forall> f. fromSense f \<or> fromAbove f \<longrightarrow> received f"
    "\<forall> f. received f \<longrightarrow> holdsAfter matter f"
    "\<forall> a b f. atLeastAsStable a b \<longrightarrow> holdsAfter b f \<longrightarrow> holdsAfter a f"
  shows "(\<forall> f. fromSense f \<longrightarrow> holdsAfter intellect f) \<and> (\<forall> f. fromAbove f \<longrightarrow> holdsAfter intellect f)"
  using assms by blast

lemma retention_of_a_species_and_recognition_of_a_sensible_as_dated_have_different_extensions:
  fixes universalForm sensible :: "'kind"
    and retained dated intellectual :: "'kind \<Rightarrow> bool"
  assumes "retained universalForm \<and> intellectual universalForm \<and> \<not> dated universalForm"
    "retained sensible \<and> dated sensible"
  shows "(\<exists> x. retained x \<and> intellectual x \<and> \<not> dated x) \<and> (\<exists> x. retained x \<and> dated x) \<and> universalForm \<noteq> sensible"
  using assms by metis

lemma bodily_retention_in_the_animal_and_intellectual_retention_by_the_soul_itself_do_not_have_the_same_subject:
  fixes composite mind :: "'person"
    and sensory intelligible :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and usesOrgan :: "'kind \<Rightarrow> bool"
  assumes "bearer sensory = composite \<and> usesOrgan sensory"
    "bearer intelligible = mind \<and> \<not> usesOrgan intelligible"
    "composite \<noteq> mind"
  shows "(bearer sensory \<noteq> bearer intelligible \<and> sensory \<noteq> intelligible) \<and> \<not> (\<forall> k. bearer k = mind \<longrightarrow> usesOrgan k)"
  using assms by metis

lemma remembering_ones_earlier_act_of_understanding_does_not_make_the_nature_understood_essentially_past:
  fixes yesterday today :: "'person"
    and oneNature :: "'kind"
    and timeOf :: "'person \<Rightarrow> nat"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and reflectsOn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essentiallyAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "timeOf yesterday < timeOf today"
    "objectOf yesterday = oneNature \<and> objectOf today = oneNature"
    "reflectsOn today yesterday"
    "\<forall> k n. essentiallyAt k n \<longrightarrow> (\<forall> a. objectOf a = k \<longrightarrow> timeOf a = n)"
  shows "(reflectsOn today yesterday \<and> objectOf yesterday = objectOf today \<and> yesterday \<noteq> today) \<and> \<not> essentiallyAt oneNature (timeOf yesterday)"
  using assms by (metis less_irrefl)

lemma the_acquired_middle_state_retains_the_form_and_can_resume_consideration_without_itself_being_current_consideration:
  shows "(has_intelligible_form79 Habitual79 \<and> is_able_to_resume79 Habitual79 \<and> \<not> is_considering79 Habitual79) \<and> \<not> is_able_to_resume79 BeforeLearning79 \<and> is_considering79 Considering79 \<and> \<not> (\<forall> s. has_intelligible_form79 s \<longrightarrow> is_considering79 s)"
  by (auto simp: has_intelligible_form79.simps is_considering79.simps is_able_to_resume79.simps; metis has_intelligible_form79.simps(2) is_considering79.simps(2))

end
