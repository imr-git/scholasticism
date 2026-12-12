theory Shame_And_Reproach
  imports Parts_Of_Temperance
begin

lemma a_praiseworthy_fear_need_not_be_a_perfected_virtue:
  fixes praiseworthy presupposesUnsettledDisposition perfectedVirtue :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "praiseworthy shame"
    "presupposesUnsettledDisposition shame"
    "\<forall> a. perfectedVirtue a \<longrightarrow> \<not> presupposesUnsettledDisposition a"
  shows "\<exists> a. praiseworthy a \<and> \<not> perfectedVirtue a"
  using assms by blast

lemma fear_of_reproach_can_inhibit_an_act_otherwise_within_the_will:
  fixes anticipatesReproach avoidsShamefulAct :: "'a \<Rightarrow> bool"
    and difficultToControlReproach :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "anticipatesReproach act"
    "difficultToControlReproach act"
    "\<forall> a. anticipatesReproach a \<longrightarrow> difficultToControlReproach a \<longrightarrow> avoidsShamefulAct a"
  shows "avoidsShamefulAct act"
  using assms by blast

lemma the_weight_given_to_a_witness_matters_to_shame:
  fixes greaterWeight greaterShameBefore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and judge passerby :: "'p"
  assumes "greaterWeight judge passerby"
    "\<forall> p q. greaterWeight p q \<longrightarrow> greaterShameBefore p q"
  shows "greaterShameBefore judge passerby"
  using assms by blast

lemma the_absence_of_current_shame_can_have_opposite_explanations:
  fixes feelsShameNow wouldBeAshamedIfGuilty :: "'p \<Rightarrow> bool"
    and virtuous shameless :: "'p"
  assumes "\<not> feelsShameNow virtuous \<and> wouldBeAshamedIfGuilty virtuous"
    "\<not> feelsShameNow shameless \<and> \<not> wouldBeAshamedIfGuilty shameless"
  shows "(\<exists> p. \<not> feelsShameNow p \<and> wouldBeAshamedIfGuilty p) \<and> (\<exists> p. \<not> feelsShameNow p \<and> \<not> wouldBeAshamedIfGuilty p)"
  using assms by blast

end
