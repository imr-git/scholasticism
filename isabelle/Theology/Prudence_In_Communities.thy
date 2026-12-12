theory Prudence_In_Communities
  imports Prudence_Integral_Parts
begin

lemma governance_of_a_whole_community_extends_to_more_than_a_private_end:
  fixes publicOffice privateConcern :: "'e \<Rightarrow> bool"
    and commonGood :: "'e"
  assumes "publicOffice commonGood"
    "\<not> privateConcern commonGood"
  shows "\<not> (\<forall> e. publicOffice e \<longrightarrow> privateConcern e)"
  using assms by blast

lemma political_obedience_can_exercise_the_citizens_own_practical_judgment:
  fixes directed reasonsAboutAct :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "directed citizen"
    "reasonsAboutAct citizen"
  shows "\<not> (\<forall> p. directed p \<longrightarrow> \<not> reasonsAboutAct p)"
  using assms by (rule being_governed_does_not_remove_an_agents_own_practical_judgment)

lemma a_household_common_end_can_differ_from_both_private_and_civic_ends:
  fixes own house city :: "'e"
  assumes "house \<noteq> own"
    "house \<noteq> city"
  shows "\<exists> e. e \<noteq> own \<and> e \<noteq> city"
  using assms by blast

lemma preserving_a_common_good_and_setting_its_order_are_distinct_offices:
  fixes officeEnd :: "'o \<Rightarrow> 'e"
    and governance defense :: "'o"
    and ordering preserving :: "'e"
  assumes "officeEnd governance = ordering"
    "officeEnd defense = preserving"
    "ordering \<noteq> preserving"
  shows "governance \<noteq> defense"
  using assms by metis

end
