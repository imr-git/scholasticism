theory The_End_That_Appears_Good_And_The_Smith_Without_Iron
  imports Moral_Virtue_Division Prudence_In_Action
begin

lemma universal_knowledge_can_remain_when_the_particular_end_appears_wrongly:
  fixes prudence knows judges endRight moral :: "'p \<Rightarrow> bool"
  assumes practical: "prudence wise" and cases_rule: "\<forall>p. prudence p \<longrightarrow> judges p"
    and ends: "\<forall>p. judges p \<longrightarrow> endRight p" and habit: "\<forall>p. endRight p \<longrightarrow> moral p"
    and rule_known: "knows tempted" and appearance: "\<not> endRight tempted"
  shows "(moral wise \<and> endRight wise) \<and> (knows tempted \<and> \<not> prudence tempted) \<and> \<not> (\<forall>p. knows p \<longrightarrow> prudence p)"
proof -
  have stable: "moral wise" by (rule practical_reason_requires_well_disposed_ends[where prudent=prudence and habituallyJudgesParticulars=judges and habituallyRightEnd=endRight and moral=moral and agent=wise, OF practical cases_rule ends habit])
  show ?thesis using stable practical cases_rule ends rule_known appearance by auto
qed

lemma the_priority_of_apprehension_over_appetite_need_not_extend_to_all_rational_operations:
  "((0::nat) = 0 \<or> 0 = 2) \<and> ((1::nat) = 1 \<and> ((2::nat) = 0 \<or> 2 = 2)) \<and>
   (0 < (1::nat) \<and> 1 < (2::nat)) \<and> \<not> (\<forall>r a::nat. (r = 0 \<or> r = 2) \<longrightarrow> a = 1 \<longrightarrow> r < a)"
  by auto

lemma the_smiths_persistent_skill_and_the_prudent_agents_end_have_different_conditions:
  fixes skilled hasIron canForge prudent upright :: "'p \<Rightarrow> bool"
  assumes trained: "skilled smith" and empty_shop: "\<not> hasIron smith" and uses: "\<forall>p. canForge p \<longrightarrow> hasIron p"
    and choice: "prudent agent" and ends: "\<forall>p. prudent p \<longrightarrow> upright p"
  shows "(skilled smith \<and> \<not> canForge smith) \<and> upright agent \<and> \<not> (\<forall>p. skilled p \<longrightarrow> hasIron p)"
  using assms by auto

lemma good_counsel_about_means_can_coexist_with_the_absence_of_prudence:
  fixes counsels judges rightEnd prudent :: "'p \<Rightarrow> bool"
  assumes advice: "counsels adviser" and insight: "judges adviser" and wrong: "\<not> rightEnd adviser"
    and requires_end: "\<forall>p. prudent p \<longrightarrow> rightEnd p"
  shows "(counsels adviser \<and> judges adviser \<and> \<not> prudent adviser) \<and> \<not> (\<forall>p. counsels p \<longrightarrow> prudent p)"
proof -
  have distinction: "judges adviser \<and> \<not> prudent adviser"
    by (rule right_judgment_without_right_appetite_does_not_establish_prudence[where judgesCorrectly=judges and wantsRightEnd=rightEnd and prudent=prudent and person=adviser, OF insight wrong requires_end])
  show ?thesis using distinction advice by auto
qed

end
