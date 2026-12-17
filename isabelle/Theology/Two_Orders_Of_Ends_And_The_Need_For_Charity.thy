theory Two_Orders_Of_Ends_And_The_Need_For_Charity
  imports Moral_Virtue_Connection
begin

lemma a_shared_acquired_disposition_need_not_make_its_bearer_good_without_qualification:
  assumes "acquired person" "\<not> charity person" "\<And>p. good p \<Longrightarrow> charity p"
  shows "acquired person \<and> \<not> good person \<and> \<not> (\<forall>p. acquired p \<longrightarrow> good p)"
  using assms by blast

lemma a_habit_acquired_for_a_particular_end_and_a_habit_ordered_beyond_human_power_are_distinct:
  assumes training: "acquired civic" and given: "higher infused" and beyond: "\<not> natural infused"
    and limit: "\<forall>h. acquired h \<longrightarrow> natural h"
  shows "acquired civic \<and> higher infused \<and> \<not> acquired infused \<and> civic \<noteq> infused"
proof -
  have "higher infused \<and> \<not> acquired infused"
    using practice_cannot_exceed_the_measure_of_its_principle[where h=infused and acquired=acquired and divineMeasure=higher and humanMeasure=natural, OF given beyond limit] .
  with training show ?thesis by auto
qed

lemma the_dependence_of_infused_prudence_on_charity_reaches_every_virtue_requiring_it:
  fixes virtue :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
  assumes choice: "\<And>p v. virtue p v \<Longrightarrow> prudent p" and principle: "\<And>p. prudent p \<Longrightarrow> rightUltimate p"
    and endInLove: "\<And>p. rightUltimate p \<Longrightarrow> charity p"
  shows "(virtue person field \<longrightarrow> charity person) \<and> (\<not> charity person \<longrightarrow> (\<forall>v. \<not> virtue person v))"
proof -
  have needed: "charity person" if given: "virtue person v" for v
    apply (rule the_completely_virtuous_end_requires_charity[where infusedMoral="\<lambda>p. virtue p v"
      and infusedPrudence=prudent and rightUltimate=rightUltimate])
    using given choice principle endInLove by blast+
  then show ?thesis by blast
qed

lemma virtue_which_perfects_spiritual_life_requires_the_love_by_which_one_passes_from_death:
  assumes "completeVirtue \<Longrightarrow> spirituallyAlive" "\<not> loves \<Longrightarrow> \<not> spirituallyAlive"
  shows "\<not> loves \<longrightarrow> \<not> completeVirtue"
  using assms by blast

lemma an_order_to_a_particular_end_does_not_settle_the_order_to_the_last_end:
  "\<exists> inAnOrder wellDirected :: bool \<Rightarrow> bool. (\<forall>e. inAnOrder e \<longrightarrow> wellDirected e) \<and>
    (\<exists>e. inAnOrder e \<and> wellDirected e) \<and> \<not> (\<forall>e. wellDirected e)"
  by (rule exI[where x="\<lambda>v. v = True"], rule exI[where x="\<lambda>v. v = True"], auto)

lemma the_reading_about_direction_by_charity_requires_its_internal_principle:
  assumes "\<And>s. perfect s \<Longrightarrow> directed s" "\<And>s. directed s \<Longrightarrow> loves s"
  shows "(\<forall>s. perfect s \<longrightarrow> loves s) \<and> (\<forall>s. \<not> loves s \<longrightarrow> \<not> perfect s)"
  using assms by blast

end
