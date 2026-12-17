theory Angelic_Nature_And_Fault
  imports Lombard_Angelic_Innocence_Arguments Creation_And_Angelic_Time
begin

lemma shared_angelic_endowments_allow_unequal_acuity_without_ignorance:
  fixes acuity :: "'a \<Rightarrow> nat"
  assumes "\<And>a. spiritual a \<and> immortal a" "0 < acuity lower" "acuity lower < acuity higher"
  shows "(spiritual lower \<and> immortal lower) \<and> (spiritual higher \<and> immortal higher) \<and> acuity lower \<noteq> 0 \<and> acuity lower \<noteq> acuity higher"
  using assms by auto

lemma absence_of_initial_beatitude_does_not_entail_created_malice:
  "\<exists>(malice :: bool \<Rightarrow> bool) (beatitude :: bool \<Rightarrow> bool). (\<forall>s. \<not> beatitude s) \<and> \<not> malice False \<and> malice True"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>_. False"]) simp

lemma the_creation_called_heaven_can_precede_the_formation_called_light:
  assumes nature: "has first nature" and unconfirmed: "\<not> has first adherence" and changed: "has later adherence"
  shows "nature \<noteq> adherence \<and> first \<noteq> later"
proof -
  have forms: "nature \<noteq> adherence" by (rule form_in_one_respect_coexists_with_an_absence_of_form_in_another[where hasForm=has and angel=first and nature=nature and confirmation=adherence, OF nature unconfirmed])
  from forms unconfirmed changed show ?thesis by blast
qed

lemma a_wholly_good_creative_source_excludes_malice_as_a_constituent_of_the_original_nature:
  assumes "\<And>f. original f \<Longrightarrow> from_creator f" "\<And>f. from_creator f \<Longrightarrow> \<not> vicious f"
  shows "\<not> (\<exists>f. original f \<and> vicious f)" using assms by blast

lemma a_just_condemnation_of_voluntary_fault_distinguishes_it_from_created_nature:
  assumes "\<not> condemned nature" "condemned fault"
  shows "nature \<noteq> fault" using assms by blast

lemma the_proposed_readings_of_the_work_in_job_allow_created_nature_without_created_malice:
  fixes body ordering forming :: "'reading"
  assumes "work_of_god body \<and> work_of_god ordering \<and> work_of_god forming"
    "\<not> makes_malice body \<and> \<not> makes_malice ordering \<and> \<not> makes_malice forming"
  shows "(\<forall>x. (x = body \<or> x = ordering \<or> x = forming) \<longrightarrow> work_of_god x \<and> \<not> makes_malice x) \<and>
      \<not> (\<forall>x. work_of_god x \<longrightarrow> makes_malice x)" using assms by blast

lemma a_permitted_trial_can_benefit_its_subject_against_the_tempters_intention:
  assumes "intends a" "\<not> permitted a" "\<And>x. accomplished x \<Longrightarrow> permitted x" "accomplished b \<and> benefits b" "\<not> intends b"
  shows "intends a \<and> \<not> accomplished a \<and> (\<exists>x. accomplished x \<and> benefits x \<and> \<not> intends x)" using assms by blast

lemma forfeiting_a_possible_beatitude_does_not_require_ever_having_possessed_it:
  "\<exists>(stands :: bool \<Rightarrow> bool) (receives :: bool \<Rightarrow> bool).
    (\<forall>course. stands course \<longrightarrow> receives course) \<and> stands True \<and> \<not> receives False \<and> \<not> stands False"
  by (rule exI[of _ id], rule exI[of _ id]) simp

lemma murderous_from_the_beginning_of_human_history_need_not_mean_evil_at_angelic_creation:
  "\<exists>(murderous :: nat \<Rightarrow> bool). (\<forall>t. 1 \<le> t \<longrightarrow> murderous t) \<and> \<not> murderous 0"
  by (rule exI[of _ "\<lambda>t. 1 \<le> t"]) simp

lemma natural_knowledge_and_love_can_precede_the_grace_required_for_merit:
  assumes "knows_origin a \<and> knows_maker a \<and> knows_fellows a \<and> loves a" "\<not> grace a" "\<And>x. meritorious x \<Longrightarrow> grace x"
  shows "(knows_origin a \<and> knows_maker a \<and> knows_fellows a) \<and> loves a \<and> \<not> meritorious a" using assms by blast

end
