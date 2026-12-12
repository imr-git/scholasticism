theory The_Giver_And_Recipient_Of_Habits_Of_Knowledge
  imports Receptive_Power_Images_And_The_Use_Of_Reason
begin

lemma the_order_of_natures_governs_the_comparative_rank_of_perfections_if_the_recipient_alone_measures_them:
  fixes angel soul :: "'s"
    and superiorNature superiorKnowledge :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "superiorNature angel soul"
    "\<forall> s t. superiorNature s t \<longrightarrow> superiorKnowledge s t"
  shows "superiorKnowledge angel soul"
  using assms by blast

lemma discursive_use_establishes_an_inferiority_of_knowledge_if_it_measures_the_knowledge_as_a_whole:
  fixes angel soul :: "'s"
    and discursive :: "'s \<Rightarrow> bool"
    and superior :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "discursive soul"
    "\<not> discursive angel"
    "\<forall> s t. \<not> discursive s \<longrightarrow> discursive t \<longrightarrow> superior s t"
  shows "superior angel soul"
  using assms by blast

lemma the_argument_from_immateriality_attributes_the_recipients_bodily_relation_to_the_knowledge_as_a_whole:
  fixes angel soul :: "'s"
    and bodilyMode :: "'s \<Rightarrow> bool"
    and moreImmaterial superior :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "bodilyMode soul"
    "\<not> bodilyMode angel"
    "\<forall> x y. \<not> bodilyMode x \<longrightarrow> bodilyMode y \<longrightarrow> moreImmaterial x y"
    "\<forall> x y. moreImmaterial x y \<longrightarrow> superior x y"
  shows "superior angel soul"
  using assms by blast

lemma the_inferiority_read_in_hebrews_is_restricted_to_suffering_death_on_the_counterarguments_reading:
  fixes suffering knowledge :: "'r"
    and below :: "'r \<Rightarrow> bool"
  assumes "below suffering"
    "\<forall> r. below r \<longrightarrow> r = suffering"
    "knowledge \<noteq> suffering"
  shows "below suffering \<and> \<not> below knowledge"
  using assms by blast

lemma the_demand_for_constant_actual_attention_requires_comparing_every_mode_by_the_absolute_maximum:
  fixes perfect alwaysAttending habitualWithInterval :: "bool"
  assumes "perfect"
    "perfect \<longrightarrow> alwaysAttending"
    "habitualWithInterval \<longrightarrow> \<not> alwaysAttending"
  shows "\<not> habitualWithInterval"
  using assms by blast

lemma uninterrupted_vision_and_the_highest_human_mode_of_infused_knowledge_can_belong_to_distinct_acts:
  fixes occasion :: "'t"
    and vision infused :: "'k"
    and actual :: "'k \<Rightarrow> 't \<Rightarrow> bool"
    and humanlyPerfect :: "'k \<Rightarrow> bool"
  assumes "\<forall> t. actual vision t"
    "humanlyPerfect infused"
    "\<not> actual infused occasion"
  shows "(actual vision occasion \<and> humanlyPerfect infused) \<and> vision \<noteq> infused"
  using assms by blast

lemma an_untraversed_case_makes_a_habit_useless_only_if_every_case_must_be_actualized:
  fixes within exercised :: "'o \<Rightarrow> bool"
    and useful :: "bool"
  assumes "\<exists> x. within x \<and> \<not> exercised x"
    "useful \<longrightarrow> (\<forall> x. within x \<longrightarrow> exercised x)"
  shows "\<not> useful"
  using assms by blast

lemma if_every_perfection_outranks_its_subject_absolutely_a_created_habit_would_outrank_christs_soul:
  fixes soul habit :: "'x"
    and perfects superior :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and present :: "'x \<Rightarrow> bool"
  assumes "present habit \<longrightarrow> perfects habit soul"
    "\<forall> x y. perfects x y \<longrightarrow> superior x y"
    "\<not> superior habit soul"
  shows "\<not> present habit"
  using assms by blast

lemma a_habit_can_perfect_the_soul_in_a_respect_while_depending_on_its_subject_for_its_goodness:
  fixes habit soul :: "'x"
    and improves dependsOn outranks :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "improves habit soul"
    "dependsOn habit soul"
    "\<forall> x y. dependsOn x y \<longrightarrow> \<not> outranks x y"
  shows "(improves habit soul \<and> \<not> outranks habit soul) \<and> \<not> (\<forall> x y. improves x y \<longrightarrow> outranks x y)"
  using assms by blast

lemma a_univocal_account_of_created_human_knowing_preserves_its_habitual_genus:
  fixes human christ :: "'k"
    and genus :: "'k \<Rightarrow> 'g"
    and habit :: "'g"
    and sameHumanAccount :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "sameHumanAccount christ human"
    "\<forall> x y. sameHumanAccount x y \<longrightarrow> genus x = genus y"
    "genus human = habit"
  shows "genus christ = habit"
  using assms by metis

lemma greater_unity_of_more_perfect_knowing_yields_just_one_habit_only_if_maximum_unity_means_numerical_singleness:
  fixes present :: "'h \<Rightarrow> bool"
    and mostPerfect mostUnified :: "bool"
  assumes "mostPerfect"
    "mostPerfect \<longrightarrow> mostUnified"
    "mostUnified \<longrightarrow> (\<forall> x y. present x \<longrightarrow> present y \<longrightarrow> x = y)"
  shows "\<not> (\<exists> x y. present x \<and> present y \<and> x \<noteq> y)"
  using assms by blast

lemma unity_of_our_faith_forces_unity_of_the_source_habit_only_on_a_rule_transferring_numeric_unity_to_its_author:
  fixes faith infused :: "'k"
    and fromSource :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and singleHabit :: "'k \<Rightarrow> bool"
  assumes "fromSource faith infused"
    "singleHabit faith"
    "\<forall> x y. fromSource x y \<longrightarrow> singleHabit x \<longrightarrow> singleHabit y"
  shows "singleHabit infused"
  using assms by blast

lemma the_first_truth_on_which_faith_rests_identifies_a_divine_source_without_identifying_the_distinct_human_habits:
  fixes firstTruth divine infused :: "'k"
    and restsOn originOfFaith :: "'k \<Rightarrow> bool"
    and single :: "'k \<Rightarrow> bool"
  assumes "restsOn firstTruth"
    "\<forall> k. restsOn k \<longrightarrow> originOfFaith k"
    "firstTruth = divine"
    "single divine"
    "infused \<noteq> divine"
  shows "(originOfFaith divine \<and> single divine) \<and> infused \<noteq> firstTruth"
  using assms by blast

lemma the_same_infused_light_equates_habits_if_the_light_is_the_sole_principle_of_specification:
  fixes light :: "'o \<Rightarrow> 'l"
    and habit :: "'o \<Rightarrow> 'h"
    and a b :: "'o"
  assumes "light a = light b"
    "\<forall> x y. light x = light y \<longrightarrow> habit x = habit y"
  shows "habit a = habit b"
  using assms by blast

lemma a_single_sources_superiority_can_coexist_with_multiple_habits_in_a_recipient_using_particular_species:
  fixes a b :: "'o"
    and genus :: "'o \<Rightarrow> 'g"
    and habit :: "'o \<Rightarrow> 'h"
    and subjectOf :: "'h \<Rightarrow> 'g"
    and excellentSource :: "bool"
  assumes "excellentSource"
    "\<forall> x. subjectOf (habit x) = genus x"
    "genus a \<noteq> genus b"
  shows "excellentSource \<and> habit a \<noteq> habit b"
proof -
  have "habit a \<noteq> habit b" by (rule different_genera_require_distinct_habits[where subject_of=subjectOf and genus=genus]) (use assms in blast)+
  with assms(1) show ?thesis by blast
qed

lemma one_common_light_without_one_specific_subject_allows_distinct_habits_for_proper_knowledge:
  fixes a b :: "'o"
    and form :: "'o \<Rightarrow> 'f"
    and light :: "'o \<Rightarrow> 'l"
    and habit :: "'o \<Rightarrow> 'h"
    and properOf :: "'h \<Rightarrow> 'f"
  assumes "light a = light b"
    "form a \<noteq> form b"
    "\<forall> x. properOf (habit x) = form x"
  shows "(light a = light b \<and> habit a \<noteq> habit b) \<and> \<not> (\<forall> x y. light x = light y \<longrightarrow> habit x = habit y)"
  using assms by metis

lemma the_several_eyes_of_one_stone_support_several_habits_in_one_bearer_on_the_given_interpretation:
  fixes firstEye secondEye :: "'e"
    and onStone :: "'e \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'h"
    and inChrist :: "'h \<Rightarrow> bool"
  assumes "onStone firstEye \<and> onStone secondEye"
    "signifies firstEye \<noteq> signifies secondEye"
    "\<forall> e. onStone e \<longrightarrow> inChrist (signifies e)"
  shows "\<exists> h k. inChrist h \<and> inChrist k \<and> h \<noteq> k"
  using assms by blast

end
