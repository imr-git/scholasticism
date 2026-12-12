theory Priesthood_Of_Christ
  imports Moral_Penal_Debt Operation_And_Merit
begin

lemma the_two_directions_of_priestly_mediation:
  assumes "mediates christ god people" "mediates christ people god"
    "\<And>p. mediates p god people \<Longrightarrow> mediates p people god \<Longrightarrow> priest p" "god \<noteq> people"
  shows "priest christ \<and> (god,people) \<noteq> (people,god)" using assms by auto

datatype sacrificial_end = Remission | Peace | Union

lemma one_offering_serves_each_of_the_three_sacrificial_ends:
  assumes "serves offering Remission" "serves offering Peace" "serves offering Union"
  shows "\<forall>e. serves offering e"
proof
  fix e
  show "serves offering e" using assms by (cases e) auto
qed

lemma sharing_an_event_does_not_share_the_offering_intention:
  "\<exists>(involved :: bool \<Rightarrow> unit \<Rightarrow> bool) (offers :: bool \<Rightarrow> unit \<Rightarrow> bool).
   involved False () \<and> involved True () \<and> offers True () \<and> \<not> offers False ()"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>p _. p"]) simp

lemma full_expiation_addresses_both_stain_and_debt:
  assumes grace: "returned p" and remission: "\<forall>x. returned x \<longrightarrow> \<not> guilt x"
    and debt: "due p" and order: "\<forall>x. due x \<longrightarrow> requires_satisfaction x"
    and sacrifice: "\<And>x. requires_satisfaction x \<Longrightarrow> discharged x"
  shows "\<not> guilt p \<and> discharged p"
proof -
  have "\<not> guilt p \<and> requires_satisfaction p"
    by (rule forgiveness_can_leave_a_debt_of_satisfaction[OF grace remission debt order])
  with sacrifice show ?thesis by blast
qed

lemma repeated_commemoration_can_refer_to_one_sacrifice:
  "\<exists>commemorates :: bool \<Rightarrow> unit \<Rightarrow> bool.
   (\<forall>t. commemorates t ()) \<and> (\<exists>!s. \<forall>t. commemorates t s)"
  by (rule exI[of _ "\<lambda>_ _. True"]) (auto simp: Ex1_def)

lemma mediating_for_another_does_not_imply_needing_a_mediator:
  assumes "direct christ" "\<And>p. needs p \<Longrightarrow> \<not> direct p" "mediates christ disciple"
    "\<And>p q. mediates p q \<Longrightarrow> benefits q"
  shows "\<not> needs christ \<and> benefits disciple" using assms by blast

lemma the_reward_of_devotion_is_distinct_from_personal_expiation:
  assumes obedient: "free_work act" and ordinance: "assigned act body"
    and justice: "\<forall>a g. free_work a \<longrightarrow> assigned a g \<longrightarrow> merit a g"
    and future: "\<And>a g. merit a g \<Longrightarrow> \<exists>t. \<not> has t g" and prior: "\<And>t. has t prior"
    and condition: "needs_expiation \<Longrightarrow> guilty" and innocent: "\<not> guilty"
  shows "merit act body \<and> \<not> merit act prior \<and> \<not> needs_expiation"
proof -
  have "merit act body \<and> \<not> merit act prior \<and> body \<noteq> prior"
    by (rule bodily_glory_can_be_merited_alongside_an_unmerited_good[where free_work=free_work and assigned=assigned and has=has])
      (use obedient ordinance justice future prior in auto)
  with condition innocent show ?thesis by blast
qed

lemma an_oblation_once_made_can_have_an_enduring_consummation:
  "\<exists>(offered :: nat \<Rightarrow> bool) (attains :: nat \<Rightarrow> bool).
   (\<exists>!t. offered t) \<and> (\<forall>t. 0 < t \<longrightarrow> attains t) \<and> \<not> offered 1 \<and> attains 1"
  by (rule exI[of _ "\<lambda>t. t = 0"], rule exI[of _ "\<lambda>t. 0 < t"]) simp

lemma the_tithe_figures_precedence_over_the_levitical_priesthood:
  assumes "tithes abraham melchizedek" "descends levi abraham"
    "\<And>x p r. descends x p \<Longrightarrow> tithes p r \<Longrightarrow> figured_tithe x r"
    "\<And>p r. figured_tithe p r \<Longrightarrow> precedes r p"
  shows "figured_tithe levi melchizedek \<and> precedes melchizedek levi" using assms by blast

lemma an_unrecorded_genealogy_need_not_be_absent:
  "\<exists>(has_parent :: unit \<Rightarrow> bool) (records_parent :: unit \<Rightarrow> bool).
   has_parent () \<and> \<not> records_parent () \<and> (\<forall>p. records_parent p \<longrightarrow> has_parent p)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp

end
