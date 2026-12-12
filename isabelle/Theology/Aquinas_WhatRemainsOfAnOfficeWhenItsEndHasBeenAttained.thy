theory Aquinas_WhatRemainsOfAnOfficeWhenItsEndHasBeenAttained
  imports Aquinas_ComparingTwoRankingsAndTheirReasons
begin

lemma ending_every_act_of_bringing_a_subject_to_an_end_only_abolishes_all_authority_if_no_other_work_belongs_to_it:
  fixes escort celebration :: "'office"
    and leadsToEnd continues :: "'office \<Rightarrow> bool"
  assumes "\<forall> w. leadsToEnd w \<longrightarrow> \<not> continues w"
    "leadsToEnd escort"
    "continues celebration"
  shows "(\<not> continues escort \<and> \<not> leadsToEnd celebration) \<and> escort \<noteq> celebration"
  using assms by metis

lemma cessation_of_new_learning_only_excludes_all_illumination_if_illumination_is_exhausted_by_acquisition:
  fixes conclusion :: "'truth"
    and newLearning retained illuminated :: "'truth \<Rightarrow> bool"
  assumes "retained conclusion \<and> \<not> newLearning conclusion"
    "\<forall> t. retained t \<longrightarrow> illuminated t"
  shows "(illuminated conclusion \<and> \<not> newLearning conclusion) \<and> \<not> (\<forall> t. illuminated t \<longrightarrow> newLearning t)"
  using assms by blast

lemma if_all_the_heirs_have_attained_salvation_an_office_specified_as_bringing_an_unfinished_heir_to_it_has_no_remaining_recipient:
  fixes heir saved escorted :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. heir p \<longrightarrow> saved p"
    "\<forall> p. escorted p \<longrightarrow> heir p \<and> \<not> saved p"
  shows "\<not> (\<exists> p. escorted p)"
  using assms by blast

lemma reading_the_stars_of_deborahs_song_as_angels_identifies_the_combatants_without_itself_extending_their_action_to_all_times:
  fixes battle afterJudgment :: "'time"
    and ordered fight :: "'time \<Rightarrow> bool"
  assumes "ordered battle \<and> fight battle"
    "\<not> fight afterJudgment"
    "\<forall> t. ordered battle \<longrightarrow> ordered t"
  shows "(ordered afterJudgment \<and> \<not> fight afterJudgment) \<and> \<not> (\<forall> t. ordered t \<longrightarrow> fight t)"
  using assms by blast

lemma the_loss_of_a_journey_to_an_unattained_end_preserves_rank_and_can_leave_an_act_belonging_to_the_triumph:
  fixes minister :: "'agent"
    and reached guides glory rank celebrates :: "'agent \<Rightarrow> bool"
  assumes "reached minister"
    "\<forall> x. reached x \<longrightarrow> \<not> guides x"
    "glory minister"
    "\<forall> x. glory x \<longrightarrow> rank x"
    "\<forall> x. rank x \<longrightarrow> reached x \<longrightarrow> celebrates x"
  shows "(rank minister \<and> \<not> guides minister) \<and> celebrates minister \<and> \<not> (\<forall> x. celebrates x \<longrightarrow> guides x)"
  using attainment_of_the_end_completes_some_offices_without_removing_rank[where angel=minister and goalAttained=reached and leadsToUnattainedEnd=guides and gloryRank=glory and persists=rank, OF assms(1-4)] assms(1,5) by blast

lemma continuity_of_natural_difference_and_retained_glory_preserve_two_grounds_for_the_distinction_of_ranks:
  fixes higher lower :: "'spirit"
    and nature glory rank :: "'spirit \<Rightarrow> nat"
    and persists :: "'spirit \<Rightarrow> bool"
  assumes "persists higher \<and> persists lower"
    "\<forall> a b. persists a \<longrightarrow> persists b \<longrightarrow> a = higher \<longrightarrow> b = lower \<longrightarrow> nature b < nature a"
    "glory lower < glory higher"
    "\<forall> a b. nature b < nature a \<longrightarrow> glory b < glory a \<longrightarrow> rank b < rank a"
  shows "(nature lower < nature higher \<and> glory lower < glory higher) \<and> rank lower < rank higher \<and> higher \<noteq> lower"
  using assms by (metis less_irrefl)

lemma delivering_the_kingdom_to_the_father_removes_the_need_to_conduct_the_faithful_towards_a_still_unpossessed_fruition:
  fixes delivered enjoys conducted :: "'believer \<Rightarrow> bool"
  assumes "\<forall> p. delivered p \<longrightarrow> enjoys p"
    "\<forall> p. conducted p \<longrightarrow> \<not> enjoys p"
  shows "(\<forall> p. delivered p \<longrightarrow> \<not> conducted p) \<and> \<not> (\<exists> p. delivered p \<and> conducted p)"
  using assms by blast

lemma forgetting_a_necessary_middle_term_can_leave_assent_to_a_conclusion_while_removing_demonstrative_knowledge_of_it:
  fixes forgotten :: "'step"
    and necessary retained :: "'step \<Rightarrow> bool"
    and assent demonstrate :: "bool"
  assumes "necessary forgotten \<and> \<not> retained forgotten"
    "assent"
    "demonstrate \<longrightarrow> (\<forall> t. necessary t \<longrightarrow> retained t)"
  shows "(assent \<and> \<not> demonstrate) \<and> \<not> (assent \<longrightarrow> demonstrate)"
  using assms by blast

lemma continuous_dependence_of_the_pupils_existing_knowledge_on_light_from_the_superior_does_not_require_any_addition_to_what_is_known:
  fixes knownTruth :: "'truth"
    and retained sustainedByLight learnedAnew :: "'truth \<Rightarrow> bool"
  assumes "retained knownTruth"
    "\<forall> t. retained t \<longrightarrow> sustainedByLight t"
    "\<forall> t. \<not> learnedAnew t"
  shows "(sustainedByLight knownTruth \<and> \<not> learnedAnew knownTruth) \<and> \<not> (\<forall> t. sustainedByLight t \<longrightarrow> learnedAnew t)"
  using assms by blast

lemma the_saved_person_who_can_receive_further_illumination_need_no_longer_be_led_to_salvation:
  fixes saint :: "'person"
    and saved guided illumined :: "'person \<Rightarrow> bool"
  assumes "saved saint"
    "\<forall> p. guided p \<longrightarrow> \<not> saved p"
    "illumined saint"
  shows "(illumined saint \<and> \<not> guided saint) \<and> \<not> (\<forall> p. illumined p \<longrightarrow> guided p)"
  using assms by blast

end
