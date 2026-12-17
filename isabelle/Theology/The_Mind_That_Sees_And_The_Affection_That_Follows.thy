theory The_Mind_That_Sees_And_The_Affection_That_Follows
  imports Moral_Virtue_Division Moral_Weakness
begin

lemma immediate_obedience_would_make_knowledge_sufficient_but_one_resisting_agent_breaks_the_inference:
  fixes knows complies resists chooses :: "'p \<Rightarrow> bool"
  assumes sees: "knows person" and objects: "resists person" and opposes: "\<forall>p. resists p \<longrightarrow> \<not> chooses p"
    and effective: "\<forall>p. knows p \<longrightarrow> complies p \<longrightarrow> chooses p"
  shows "((\<forall>p. knows p \<longrightarrow> complies p) \<longrightarrow> (\<forall>p. knows p \<longrightarrow> chooses p)) \<and>
    \<not> (\<forall>p. knows p \<longrightarrow> chooses p) \<and> \<not> complies person"
proof -
  have gap: "\<not> (\<forall>p. knows p \<longrightarrow> chooses p)" by (rule resistant_appetite_defeats_intellectual_sufficiency[where knowsRule=knows and resists=resists and choosesWell=chooses and agent=person, OF sees objects opposes])
  show ?thesis using gap sees objects opposes effective by auto
qed

lemma the_qualification_about_operative_particular_knowledge_survives_a_failure_of_habitual_knowledge:
  fixes knows passion applies sins :: "'p \<Rightarrow> bool"
  assumes stored: "knows person" and stirred: "passion person" and interference: "\<forall>p. passion p \<longrightarrow> \<not> applies p"
    and force_rule: "\<forall>p. applies p \<longrightarrow> \<not> sins p" and fault: "sins person"
  shows "\<not> (\<forall>p. knows p \<longrightarrow> applies p) \<and> (knows person \<and> \<not> applies person \<and> sins person) \<and>
    \<not> (\<forall>p. knows p \<longrightarrow> \<not> sins p) \<and> (\<forall>p. sins p \<longrightarrow> \<not> applies p)"
proof -
  have gap: "\<not> (\<forall>p. knows p \<longrightarrow> applies p)" by (rule knowledge_in_habit_does_not_entail_particular_application[where knowsUniversal=knows and passionInterferes=passion and appliesHere=applies and a=person, OF stored stirred interference])
  show ?thesis using gap stored stirred interference force_rule fault by auto
qed

lemma one_can_want_the_delight_whose_absence_one_recognizes:
  "(True \<and> \<not> (1 \<le> (0::nat))) \<and> (True \<and> 1 \<le> (1::nat) \<and> \<not> (2 \<le> (1::nat))) \<and>
   (1 \<le> (2::nat) \<and> 2 \<le> (2::nat)) \<and> \<not> (\<forall>t::nat. 1 \<le> t \<longrightarrow> 2 \<le> t)"
  by (auto dest: spec[where x="1::nat"])

lemma a_participant_can_share_the_description_of_the_directing_habit_without_being_that_habit:
  fixes directs :: "'h \<Rightarrow> 'h \<Rightarrow> bool" and rectitude essentially titled :: "'h \<Rightarrow> bool"
  assumes right: "rectitude prudence" and rule_directs: "directs prudence temperance"
    and participation: "\<forall>x y. rectitude x \<longrightarrow> directs x y \<longrightarrow> titled y"
    and proper: "essentially prudence" and received: "\<not> essentially temperance"
  shows "titled temperance \<and> temperance \<noteq> prudence \<and> \<not> (\<forall>h. titled h \<longrightarrow> essentially h)"
  using assms by auto

lemma naming_the_rule_of_a_mean_does_not_identify_its_director_and_the_appetitive_habit:
  fixes faculty :: "'h \<Rightarrow> 's" and directs :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes distinguish: "intellect \<noteq> appetite" and intellectual: "faculty prudence = intellect"
    and appetitive: "faculty character = appetite" and measure: "directs prudence character"
  shows "directs prudence character \<and> prudence \<noteq> character \<and> \<not> (\<forall>h k. directs h k \<longrightarrow> h = k)"
  using assms by auto

end
