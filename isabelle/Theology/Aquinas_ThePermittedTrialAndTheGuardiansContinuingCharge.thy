theory Aquinas_ThePermittedTrialAndTheGuardiansContinuingCharge
  imports Aquinas_BirthBaptismAndTheBeginningOfAPersonalCharge
begin

lemma the_unhealed_city_and_the_exposed_vineyard_show_different_failures_of_protection_without_measuring_its_whole_extent:
  fixes city vineyard :: "'charge"
    and cure hedge other :: "'effect"
    and achieved :: "'charge \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "\<not> achieved city cure"
    "\<not> achieved vineyard hedge"
    "achieved city other \<and> achieved vineyard other"
  shows "(cure \<noteq> other \<and> hedge \<noteq> other) \<and> \<not> (\<forall> c e. \<not> achieved c e \<longrightarrow> (\<forall> f. \<not> achieved c f))"
  using assms by metis

lemma divine_permission_of_the_sufferers_trial_yields_no_argument_from_rank_alone_to_total_angelic_abandonment:
  fixes principal minister :: "'agent"
    and trial other :: "'effect"
    and prevents :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "\<not> prevents principal trial"
    "\<forall> e. \<not> prevents principal e \<longrightarrow> \<not> prevents minister e"
    "prevents minister other"
  shows "(\<not> prevents minister trial \<and> prevents minister other) \<and> trial \<noteq> other"
  using assms by metis

lemma successive_presence_in_heaven_and_at_the_ward_establishes_a_local_absence_only:
  fixes heavenly earthly :: "'stage"
    and inHeaven here effective :: "'stage \<Rightarrow> bool"
  assumes "inHeaven heavenly \<and> here earthly"
    "\<forall> t. inHeaven t \<longrightarrow> \<not> here t"
    "effective heavenly"
  shows "(\<not> here heavenly \<and> heavenly \<noteq> earthly) \<and> \<not> (\<forall> t. effective t \<longrightarrow> here t)"
  using assms by metis

lemma the_continuing_activity_of_the_adversary_supports_constant_defense_only_with_a_comparison_of_the_reach_of_the_two_offices:
  fixes onWay searched defended :: "'stage \<Rightarrow> bool"
  assumes "\<forall> t. onWay t \<longrightarrow> searched t"
    "\<forall> t. onWay t \<longrightarrow> searched t \<longrightarrow> defended t"
  shows "(\<forall> t. onWay t \<longrightarrow> defended t) \<and> \<not> (\<exists> t. onWay t \<and> \<not> defended t)"
  using assms by blast

lemma the_universal_scope_of_providence_includes_the_ward_during_a_trial_that_the_guardian_is_permitted_to_leave_unprevented:
  fixes ward :: "'person"
    and ordeal :: "'effect"
    and existsNow underProvidence guarded :: "'person \<Rightarrow> bool"
    and permitted blocks :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "existsNow ward"
    "\<forall> p. existsNow p \<longrightarrow> underProvidence p"
    "\<forall> p. underProvidence p \<longrightarrow> guarded p"
    "permitted ward ordeal"
    "\<forall> p e. permitted p e \<longrightarrow> \<not> blocks p e"
  shows "(underProvidence ward \<and> guarded ward \<and> \<not> blocks ward ordeal) \<and> \<not> (\<forall> p. guarded p \<longrightarrow> (\<forall> e. blocks p e))"
  using permitting_one_tribulation_is_compatible_with_continuing_guardianship[where person=ward and trial=ordeal and remainsUnderProvidence=underProvidence and guarded=guarded and permits=permitted and blocks=blocks] assms by blast

lemma a_city_left_to_tribulation_and_a_sufferer_left_to_pain_can_both_remain_within_the_providence_that_permits_each_event:
  fixes city sufferer :: "'person"
    and siege pain :: "'effect"
    and guarded :: "'person \<Rightarrow> bool"
    and permits :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "permits city siege \<and> permits sufferer pain"
    "guarded city \<and> guarded sufferer"
  shows "(guarded city \<and> permits city siege) \<and> (guarded sufferer \<and> permits sufferer pain) \<and> \<not> (\<forall> p e. permits p e \<longrightarrow> \<not> guarded p)"
  using assms by blast

lemma locally_leaving_the_ward_preserves_effective_care_when_the_guardian_can_know_the_need_and_reach_it_without_delay:
  fixes away :: "'stage"
    and present knows canAttend available :: "'stage \<Rightarrow> bool"
  assumes "\<not> present away"
    "knows away"
    "canAttend away"
    "\<forall> t. knows t \<longrightarrow> canAttend t \<longrightarrow> available t"
  shows "(\<not> present away \<and> available away) \<and> \<not> (\<forall> t. available t \<longrightarrow> present t)"
  using assms by blast

end
