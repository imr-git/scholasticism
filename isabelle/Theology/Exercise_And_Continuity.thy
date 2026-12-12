theory Exercise_And_Continuity
  imports Participation_And_Attainment
begin

lemma johannine_knowledge_distinguishes_eternal_life_from_bare_living:
  fixes living eternal knows :: "'p \<Rightarrow> bool"
  assumes "\<And>p. eternal p \<longleftrightarrow> knows p" "\<exists>p. living p \<and> \<not> knows p"
  shows "(\<forall>p. eternal p \<longrightarrow> knows p) \<and> (\<exists>p. living p \<and> \<not> eternal p)" using assms by blast

lemma the_description_of_a_perfect_state_can_be_realized_by_virtuous_exercise:
  fixes happy perfect_state :: "'p \<Rightarrow> bool" and exercises :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and perfect_virtue :: "'a \<Rightarrow> bool"
  assumes "\<And>p. happy p \<longleftrightarrow> perfect_state p" "\<And>p. happy p \<longleftrightarrow> (\<exists>a. exercises p a \<and> perfect_virtue a)"
  shows "\<forall>p. perfect_state p \<longleftrightarrow> (\<exists>a. exercises p a \<and> perfect_virtue a)" using assms by blast

lemma an_operation_in_its_agent_survives_the_objection_from_external_effects:
  fixes agent perfected :: "'a \<Rightarrow> 'p" and essential :: "'a \<Rightarrow> bool" and external inward :: "'a"
  assumes "\<And>a. essential a \<Longrightarrow> perfected a = agent a" "perfected external \<noteq> agent external" "perfected inward = agent inward"
  shows "\<not> essential external \<and> \<not> (\<forall>a. perfected a \<noteq> agent a)" using assms by blast

lemma a_last_perfection_in_act_reaches_exercise_under_the_form_operation_division:
  fixes form exercise still_potential ultimate :: "'g \<Rightarrow> bool" and g :: "'g"
  assumes alternatives: "form g \<or> exercise g" and capacity: "\<forall>x. form x \<longrightarrow> still_potential x"
    and fulfillment: "ultimate g" and completion: "\<forall>x. ultimate x \<longrightarrow> \<not> still_potential x"
  shows "exercise g \<and> \<not> form g"
proof
  show "exercise g" by (rule operation_as_second_act[where form=form and operation=exercise and stillPotential=still_potential and ultimateAct=ultimate and happiness=g, OF alternatives capacity fulfillment completion])
  show "\<not> form g" using capacity fulfillment completion by blast
qed

lemma interruption_separates_two_episodes_of_the_same_kind_of_exercise:
  fixes active :: "'e \<Rightarrow> nat \<Rightarrow> bool" and first second :: "'e" and before pause after :: nat
  assumes "before < pause" "pause < after" "\<And>e i j k. i < j \<Longrightarrow> j < k \<Longrightarrow> active e i \<Longrightarrow> active e k \<Longrightarrow> active e j"
    "active first before" "active second after" "\<not> active first pause"
  shows "first \<noteq> second \<and> \<not> (\<forall>t. active first t)" using assms by metis

lemma the_promise_of_angelic_continuity_answers_the_objection_from_present_interruptions:
  fixes present future :: "'e \<Rightarrow> nat \<Rightarrow> bool" and joined :: "'e \<Rightarrow> bool"
  assumes "\<And>e. joined e \<Longrightarrow> \<exists>t. \<not> present e t" "\<exists>e. joined e \<and> (\<forall>t. future e t)"
  shows "(\<not> (\<exists>e. joined e \<and> (\<forall>t. present e t))) \<and> (\<exists>e. joined e \<and> (\<forall>t. future e t) \<and> (\<exists>t. \<not> present e t))"
  using assms by blast

lemma a_rest_ordered_to_exercise_can_preserve_readiness_across_an_actual_break:
  shows "\<exists>active ready rest_for_exercise :: nat \<Rightarrow> bool. active 0 \<and> \<not> active 1 \<and> active 2 \<and>
    (\<forall>t. ready t) \<and> (\<forall>t. \<not> active t \<longrightarrow> rest_for_exercise t) \<and> \<not> (\<forall>t. active t)"
  by (rule exI[of _ "\<lambda>t::nat. t \<noteq> 1"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t::nat. t = 1"], auto)

lemma extending_unified_exercise_can_increase_present_participation:
  fixes practical contemplative :: "'l" and unified :: "'l \<Rightarrow> nat \<Rightarrow> bool" and greater :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "\<And>t. unified practical t \<Longrightarrow> unified contemplative t" "\<exists>t. unified contemplative t \<and> \<not> unified practical t"
    "\<And>a b. (\<forall>t. unified a t \<longrightarrow> unified b t) \<Longrightarrow> (\<exists>t. unified b t \<and> \<not> unified a t) \<Longrightarrow> greater b a"
  shows "greater contemplative practical \<and> practical \<noteq> contemplative" using assms by metis

lemma a_description_excludes_operation_only_given_the_objectors_incompatibility:
  fixes ultimate :: "'g" and described operation :: "'g \<Rightarrow> bool"
  assumes "described ultimate" "\<And>x. described x \<Longrightarrow> \<not> operation x"
  shows "\<not> operation ultimate" using assms by blast

lemma plurality_excludes_identifying_every_exercise_with_one_happiness:
  fixes one first second :: "'g" and exercise :: "'g \<Rightarrow> bool"
  assumes "exercise first" "exercise second" "first \<noteq> second"
  shows "\<not> (\<forall>x. exercise x \<longrightarrow> x = one)" using assms by metis

lemma divine_self_enjoyment_and_angelic_union_admit_different_accounts_of_the_act:
  fixes god divine_act angel_act :: "'g" and enjoys :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and created :: "'g \<Rightarrow> bool"
  assumes "divine_act = god" "enjoys divine_act god" "enjoys angel_act god" "created angel_act" "\<not> created god"
  shows "enjoys god god \<and> enjoys angel_act god \<and> angel_act \<noteq> divine_act" using assms by metis

end
