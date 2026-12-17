theory Faith_Articles_Disputed
  imports Faith_Evidence_Disputed
begin

lemma a_constant_hoped_for_end_suggests_constant_belief:
  fixes hope :: "'t \<Rightarrow> 'e"
    and explicitFaith :: "'t \<Rightarrow> 'c"
    and earlier later :: "'t"
  assumes "hope earlier = hope later"
    "\<forall> x y. hope x = hope y \<longrightarrow> explicitFaith x = explicitFaith y"
  shows "explicitFaith earlier = explicitFaith later"
  using assms by blast

lemma increase_attributed_to_an_ignorant_teacher_is_excluded:
  fixes grows teacherLearns :: "'t \<Rightarrow> bool"
    and epoch :: "'t"
  assumes "\<forall> x. grows x \<longrightarrow> teacherLearns x"
    "\<not> teacherLearns epoch"
  shows "\<not> grows epoch"
  using assms by blast

lemma the_analogy_from_natures_agent_prioritizes_perfection:
  fixes priorAgent perfected :: "'a \<Rightarrow> bool"
    and first :: "'a"
  assumes "priorAgent first"
    "\<forall> x. priorAgent x \<longrightarrow> perfected x"
  shows "perfected first"
  using assms by blast

lemma the_earliest_apostles_prompt_an_analogy_with_the_first_fathers:
  fixes firstInTransmission knowsMostFully :: "'s \<Rightarrow> bool"
    and fathers :: "'s"
  assumes "firstInTransmission fathers"
    "\<forall> x. firstInTransmission x \<longrightarrow> knowsMostFully x"
  shows "knowsMostFully fathers"
  using assms by blast

lemma gregory_connects_proximity_to_christ_with_fuller_apprehension:
  fixes nearer fuller :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and earlier later :: "'t"
  assumes "nearer later earlier"
    "\<forall> x y. nearer x y \<longrightarrow> fuller x y"
  shows "fuller later earlier"
  using assms by blast

lemma one_hoped_for_end_can_be_understood_more_explicitly:
  fixes hoped :: "'s \<Rightarrow> 'e"
    and nearer fuller :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and a b :: "'s"
  assumes "hoped a = hoped b"
    "nearer b a"
    "\<forall> x y. nearer x y \<longrightarrow> fuller x y"
  shows "hoped a = hoped b \<and> fuller b a"
  using assms by blast

lemma growth_of_pupils_can_occur_under_an_unchanging_teacher:
  fixes knownToTeacher earlierLearner laterLearner :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "knownToTeacher p"
    "\<not> earlierLearner p \<and> laterLearner p"
  shows "knownToTeacher p \<and> \<not> (\<forall> c. laterLearner c \<longrightarrow> earlierLearner c)"
  using assms by blast

lemma perfection_can_precede_as_agent_and_follow_in_the_recipient:
  fixes perfected :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and teacher pupil :: "'a"
    and earlier later :: "'t"
  assumes "perfected teacher earlier"
    "\<not> perfected pupil earlier \<and> perfected pupil later"
  shows "teacher \<noteq> pupil \<and> perfected pupil later"
  using assms by metis

lemma proximity_to_christ_crosses_the_boundary_of_his_advent:
  fixes closeToChrist fuller :: "'p \<Rightarrow> bool"
    and john apostles :: "'p"
  assumes "closeToChrist john"
    "closeToChrist apostles"
    "\<forall> p. closeToChrist p \<longrightarrow> fuller p"
  shows "fuller john \<and> fuller apostles"
  using assms by blast

lemma a_demonstrable_unity_challenges_the_enumeration:
  fixes article demonstrable :: "'c \<Rightarrow> bool"
    and unity :: "'c"
  assumes "demonstrable unity"
    "\<forall> x. article x \<longrightarrow> \<not> demonstrable x"
  shows "\<not> article unity"
  using assms by blast

lemma equal_obligations_challenge_exclusive_mention_of_power:
  fixes required separatelyNamed :: "'c \<Rightarrow> bool"
    and wisdom providence :: "'c"
  assumes "required wisdom \<and> required providence"
    "\<forall> c. required c \<longrightarrow> separatelyNamed c"
  shows "separatelyNamed wisdom \<and> separatelyNamed providence"
  using assms by blast

lemma one_knowledge_of_father_and_son_suggests_a_single_heading:
  fixes essence :: "'p \<Rightarrow> 'e"
    and heading :: "'p \<Rightarrow> 'h"
    and father son :: "'p"
  assumes "essence father = essence son"
    "\<forall> x y. essence x = essence y \<longrightarrow> heading x = heading y"
  shows "heading father = heading son"
  using assms by blast

lemma equal_dignity_would_imply_equal_counts_under_a_dignity_rule:
  fixes dignity :: "'p \<Rightarrow> 'd"
    and countOf :: "'p \<Rightarrow> 'n"
    and father son :: "'p"
  assumes "dignity father = dignity son"
    "\<forall> x y. dignity x = dignity y \<longrightarrow> countOf x = countOf y"
  shows "countOf father = countOf son"
  using assms by blast

lemma a_rule_of_separate_appropriation_would_require_an_article_on_the_son:
  fixes hasAppropriation separatelyNamed :: "'p \<Rightarrow> bool"
    and son :: "'p"
  assumes "hasAppropriation son"
    "\<forall> p. hasAppropriation p \<longrightarrow> separatelyNamed p"
  shows "separatelyNamed son"
  using assms by blast

lemma eucharistic_difficulty_challenges_a_heading_for_every_difficulty:
  fixes difficult needsOwnHeading :: "'c \<Rightarrow> bool"
    and eucharist :: "'c"
  assumes "difficult eucharist"
    "\<forall> c. difficult c \<longrightarrow> needsOwnHeading c"
  shows "needsOwnHeading eucharist"
  using assms by blast

lemma the_counterauthority_appeals_to_the_churchs_enumeration:
  fixes receivedByChurch authorizedEnumeration :: "'l \<Rightarrow> bool"
    and articles :: "'l"
  assumes "receivedByChurch articles"
    "\<forall> x. receivedByChurch x \<longrightarrow> authorizedEnumeration x"
  shows "authorizedEnumeration articles"
  using assms by blast

lemma a_demonstrable_heading_can_cover_contents_beyond_demonstration:
  fixes underUnity naturallyDemonstrated :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "underUnity p"
    "\<not> naturallyDemonstrated p"
  shows "\<not> (\<forall> x. underUnity x \<longrightarrow> naturallyDemonstrated x)"
  using assms by blast

lemma universal_intelligent_power_presupposes_knowledge_of_its_domain:
  fixes withinScope known :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. withinScope x"
    "\<forall> x. withinScope x \<longrightarrow> known x"
  shows "\<forall> x. known x"
  using assms by blast

lemma one_essence_and_distinct_relations_permit_two_groupings:
  fixes essence :: "'p \<Rightarrow> 'e"
    and relation :: "'p \<Rightarrow> 'r"
    and father son :: "'p"
  assumes "essence father = essence son"
    "relation father \<noteq> relation son"
  shows "essence father = essence son \<and> father \<noteq> son"
  using assms by metis

lemma different_missions_explain_plurality_without_inequality_of_dignity:
  fixes dignity :: "'p \<Rightarrow> 'd"
    and sent :: "'p \<Rightarrow> bool"
    and father son :: "'p"
  assumes "dignity father = dignity son"
    "\<not> sent father \<and> sent son"
  shows "dignity father = dignity son \<and> \<not> (\<forall> p q. dignity p = dignity q \<longrightarrow> (sent p \<longleftrightarrow> sent q))"
  using assms by metis

lemma common_sanctification_admits_several_appropriations:
  fixes byWisdom byCharity sharesSanctifyingWork :: "'p \<Rightarrow> bool"
    and son spirit :: "'p"
  assumes "byWisdom son \<and> byCharity spirit"
    "\<forall> p. byWisdom p \<longrightarrow> sharesSanctifyingWork p"
    "\<forall> p. byCharity p \<longrightarrow> sharesSanctifyingWork p"
  shows "sharesSanctifyingWork son \<and> sharesSanctifyingWork spirit"
  using assms by blast

lemma two_eucharistic_aspects_can_fall_under_existing_heads:
  fixes sacramental miraculous coveredByGrace coveredByPower :: "'a \<Rightarrow> bool"
    and rite presence :: "'a"
  assumes "sacramental rite \<and> miraculous presence"
    "\<forall> x. sacramental x \<longrightarrow> coveredByGrace x"
    "\<forall> x. miraculous x \<longrightarrow> coveredByPower x"
  shows "coveredByGrace rite \<and> coveredByPower presence"
  using assms by blast

end
