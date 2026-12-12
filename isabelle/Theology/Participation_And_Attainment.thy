theory Participation_And_Attainment
  imports The_Soul_And_Its_Object Moral_Attainment
begin

lemma essential_beatitude_and_its_received_participation_have_distinct_bearers:
  fixes god gift :: "'g" and essential created :: "'g \<Rightarrow> bool" and shares :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "essential god" "shares gift god" "\<And>x y. shares x y \<Longrightarrow> created x"
    "\<And>x. essential x \<Longrightarrow> \<not> created x"
  shows "created gift \<and> \<not> essential gift \<and> gift \<noteq> god" using assms by metis

lemma the_unique_supreme_object_can_be_attained_by_a_distinct_good:
  fixes god target enjoyment :: "'g" and supreme :: "'g \<Rightarrow> bool" and enjoys :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "supreme god" "supreme target" "\<And>x y. supreme x \<Longrightarrow> supreme y \<Longrightarrow> x = y"
    "enjoys enjoyment target" "enjoyment \<noteq> god"
  shows "target = god \<and> enjoys enjoyment god \<and> \<not> supreme enjoyment" using assms by metis

lemma reserving_fruition_for_god_leaves_room_for_a_created_act_called_an_end:
  fixes god act :: "'g" and enjoys :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and ultimate_object created :: "'g \<Rightarrow> bool"
  assumes "\<And>a o'. enjoys a o' \<Longrightarrow> ultimate_object o'" "\<And>o'. ultimate_object o' \<Longrightarrow> o' = god"
    "\<exists>o'. enjoys act o'" "created act" "\<not> created god"
  shows "enjoys act god \<and> (\<exists>o'. ultimate_object o' \<and> enjoys act o') \<and> act \<noteq> god" using assms by metis

lemma the_effect_of_a_beatifying_cause_is_made_even_when_its_cause_is_uncreated:
  fixes cause happiness :: "'g" and produces :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and made :: "'g \<Rightarrow> bool"
  assumes "produces cause happiness" "\<And>x y. produces x y \<Longrightarrow> made y" "\<not> made cause"
  shows "made happiness \<and> happiness \<noteq> cause \<and> \<not> (\<forall>x y. produces x y \<longrightarrow> made x)" using assms by metis

lemma identifying_the_adequate_object_preserves_the_createdness_of_its_attainment:
  fixes god target act :: "'g" and desired created participated inheres :: "'g \<Rightarrow> bool"
    and supplies :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes division: "\<And>g. g = god \<or> created g" and receives: "\<And>g. created g \<Longrightarrow> participated g"
    and limited: "\<And>g. participated g \<Longrightarrow> \<exists>x. desired x \<and> \<not> supplies g x"
    and enough: "adequate_good desired supplies target" and source: "\<not> created god"
    and human: "inheres act" and creaturely: "\<forall>g. inheres g \<longrightarrow> created g"
  shows "target = god \<and> \<not> created target \<and> created act \<and> target \<noteq> act"
proof -
  have witness: "\<exists>g. adequate_good desired supplies g" using enough by blast
  have unique: "\<forall>g. adequate_good desired supplies g \<longrightarrow> g = god"
    by (rule conjunct2[OF a_witness_of_complete_satisfaction_identifies_the_object_as_god[OF division receives limited witness]])
  have same: "target = god" using unique enough by blast
  show ?thesis by (rule conjI[OF same uncreated_object_created_attainment[OF same source human creaturely]])
qed

lemma identity_with_the_divine_essence_entails_uncreatedness_in_the_objectors_sense:
  fixes happiness god :: "'g" and created :: "'g \<Rightarrow> bool"
  assumes "god = happiness" "\<not> created god"
  shows "\<not> created happiness" using assms by simp

lemma identifying_the_natural_object_by_augustines_rule_requires_rectitude:
  fixes g god :: "'g" and natural ought :: "'g \<Rightarrow> bool"
  assumes "natural g" "\<And>x. natural x \<Longrightarrow> ought x" "\<And>x. ought x \<Longrightarrow> x = god"
  shows "g = god" using assms by blast

end
