theory Aquinas_TheTwoAdventsAndThePriorGift
  imports Aquinas_ThreeMeaningsOfTheBookOfLife
begin

lemma the_reading_of_the_two_advents_remains_consistent_with_an_unseen_ground_of_mercy_in_a_just_work:
  fixes first second :: "'person"
    and divineWork mercy equity showsMercy showsEquity measured :: "'person \<Rightarrow> bool"
    and depends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and gratuitous :: "'kind \<Rightarrow> bool"
  assumes "divineWork first \<and> divineWork second"
    "showsMercy first \<and> showsEquity second"
    "\<forall> w. divineWork w \<longrightarrow> mercy w \<or> equity w"
    "\<forall> w. divineWork w \<longrightarrow> measured w"
    "\<forall> w. measured w \<longrightarrow> equity w"
    "\<forall> w. divineWork w \<longrightarrow> equity w \<longrightarrow> (\<exists> g. depends w g \<and> gratuitous g)"
    "\<forall> w g. depends w g \<longrightarrow> gratuitous g \<longrightarrow> mercy w"
    "\<not> showsMercy second"
  shows "(showsMercy first \<and> equity first) \<and> (showsEquity second \<and> mercy second) \<and> (\<exists> g. depends second g \<and> gratuitous g) \<and> \<not> (\<forall> w. equity w \<longrightarrow> showsMercy w)"
  proof -
  have m: "\<forall> w. divineWork w \<longrightarrow> mercy w \<longrightarrow> equity w" using assms(4,5) by blast
  have e: "\<forall> w. divineWork w \<longrightarrow> equity w \<longrightarrow> mercy w" using assms(6,7) by blast
  have pair: "(showsMercy first \<and> equity first) \<and> (showsEquity second \<and> mercy second) \<and> (\<forall> w. divineWork w \<longrightarrow> mercy w \<and> equity w)" using the_two_advents_can_display_different_aspects_while_each_work_contains_both_mercy_and_equity[where first=first and second=second and divineWork=divineWork and mercy=mercy and equity=equity and showsMercy=showsMercy and showsEquity=showsEquity, OF assms(1-3) m e] by blast
  show ?thesis using pair assms(1,6,8) by blast
qed

end
