theory The_Seeds_In_The_Soul_And_Wisdoms_Four_Lessons
  imports Moral_Virtue_Origins Moral_Theological_Virtues
begin

lemma immediate_direction_to_god_does_not_supply_all_the_fitting_dispositions_concerning_other_things:
  fixes theological :: "'g \<Rightarrow> bool" and corresponds :: "'h \<Rightarrow> 'g \<Rightarrow> bool" and infused neededForOther :: "'h \<Rightarrow> bool"
  assumes g: "theological p" and fit: "\<forall>g. theological g \<longrightarrow> (\<exists>h. corresponds h g)"
    and origin: "\<forall>h g. corresponds h g \<longrightarrow> theological g \<longrightarrow> infused h" and work: "\<forall>h. corresponds h p \<longrightarrow> neededForOther h"
  shows "theological p \<and> (\<exists>h. corresponds h p \<and> infused h \<and> neededForOther h)"
proof -
  have result: "\<exists>h. corresponds h p \<and> infused h"
    by (rule supernatural_principle_calls_for_proportionate_operative_habit[where theological=theological and corresponds=corresponds and infused=infused and p=p, OF g fit origin])
  show ?thesis using result g work by blast
qed

lemma the_production_of_one_moral_habit_by_practice_does_not_settle_the_source_of_another:
  fixes moral practice higher directGift :: "'h \<Rightarrow> bool"
  assumes "moral trained \<and> practice trained" "moral received \<and> higher received"
    "\<forall>h. higher h \<longrightarrow> \<not> practice h" "\<forall>h. higher h \<longrightarrow> directGift h"
  shows "(moral trained \<and> practice trained) \<and> (moral received \<and> directGift received \<and> \<not> practice received) \<and>
    \<not> (\<forall>h. moral h \<longrightarrow> practice h)" using assms by blast

lemma wisdoms_teaching_of_four_virtues_requires_a_further_premise_to_establish_infusion:
  fixes teaches infused :: "'v \<Rightarrow> bool"
  assumes "teaches temperance \<and> teaches justice \<and> teaches prudence \<and> teaches courage" "\<forall>v. teaches v \<longrightarrow> infused v"
  shows "infused temperance \<and> infused justice \<and> infused prudence \<and> infused courage" using assms by blast

lemma the_two_readings_of_the_end_in_the_last_reply_have_different_consequences_for_natural_seeds:
  fixes within seedEnough additionRequired :: "'e \<Rightarrow> bool"
  assumes "within ordinary \<and> seedEnough ordinary" "\<not> within higher" "\<forall>e. seedEnough e \<longrightarrow> within e"
    "\<forall>e. \<not> seedEnough e \<longrightarrow> additionRequired e" "\<forall>e. seedEnough e \<longrightarrow> \<not> additionRequired e"
  shows "(\<not> seedEnough higher \<and> additionRequired higher) \<and> (seedEnough ordinary \<and> \<not> additionRequired ordinary) \<and> ordinary \<noteq> higher"
  using assms by blast

lemma an_operative_principle_added_for_a_higher_end_is_distinct_from_a_natural_seed:
  fixes natural :: "'p \<Rightarrow> bool" and directs :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and within :: "'e \<Rightarrow> bool"
  assumes ini: "natural seed" and above: "\<not> within e" and bound: "\<forall>p g. natural p \<longrightarrow> directs p g \<longrightarrow> within g"
    and provided: "\<exists>p. directs p e"
  shows "\<exists>p. directs p e \<and> \<not> natural p \<and> seed \<noteq> p"
proof -
  have result: "\<exists>p. directs p e \<and> \<not> natural p"
    by (rule supernatural_end_requires_a_superadded_principle[where natural=natural and directs=directs and withinNature=within and beatitude=e, OF above bound provided])
  show ?thesis using result ini by blast
qed

end
