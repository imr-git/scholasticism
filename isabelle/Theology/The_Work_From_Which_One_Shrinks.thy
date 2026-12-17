theory The_Work_From_Which_One_Shrinks
  imports Wanting_Counsel_And_Finding_It
begin

lemma an_instrumental_hindrance_can_coexist_with_help_or_hindrance_in_deliberate_action:
  fixes moderate severe careful confused aided impeded bodily :: "'p \<Rightarrow> bool"
  assumes mild: "moderate a" and strong: "severe b" and care: "\<forall>x. moderate x \<longrightarrow> careful x"
    and benefit: "\<forall>x. careful x \<longrightarrow> aided x" and disorder: "\<forall>x. severe x \<longrightarrow> confused x"
    and cost: "\<forall>x. confused x \<longrightarrow> impeded x" and instruments: "bodily a \<and> bodily b"
  shows "(bodily a \<and> aided a) \<and> (bodily b \<and> impeded b)"
proof -
  have both: "aided a \<and> impeded b"
    by (rule moderate_and_overwhelming_fear[OF mild strong care benefit disorder cost])
  show ?thesis using both instruments by blast
qed

lemma the_breakdown_of_deliberation_can_impede_an_execution_while_leaving_the_wish_to_consult:
  fixes fear grave seeks magnifies sound finds executes :: "'p \<Rightarrow> bool"
  assumes fright: "fear p" and size: "\<forall>x. fear x \<longrightarrow> grave x" and consult: "\<forall>x. grave x \<longrightarrow> seeks x"
    and bias: "magnifies p" and distortion: "\<forall>x. magnifies x \<longrightarrow> \<not> sound x"
    and success: "\<forall>x. finds x \<longrightarrow> sound x" and plan: "\<forall>x. executes x \<longrightarrow> finds x"
  shows "seeks p \<and> \<not> executes p"
proof -
  have earlier: "(seeks p \<and> \<not> finds p) \<and> \<not> (\<forall>x. seeks x \<longrightarrow> finds x)"
    by (rule severe_fear_can_prompt_a_search_for_counsel_which_the_agent_cannot_complete[OF fright size consult bias distortion success])
  show ?thesis using earlier plan by blast
qed

lemma greater_difficulty_crossing_the_same_beam_need_not_make_a_fall_inevitable:
  shows "\<exists>beam :: bool \<Rightarrow> unit. \<exists>unsettled :: bool \<Rightarrow> bool. \<exists>falls :: bool \<Rightarrow> bool \<Rightarrow> bool.
    beam True = beam False \<and> unsettled True \<and> \<not> unsettled False \<and>
    (\<exists>h. falls True h) \<and> (\<exists>h. \<not> falls True h) \<and> (\<forall>h. \<not> falls False h)"
  apply (rule exI[of _ "\<lambda>b :: bool. ()"])
  apply (rule exI[of _ "\<lambda>high :: bool. high"])
  apply (rule exI[of _ "\<lambda>high :: bool. \<lambda>h :: bool. high \<and> h"])
  by auto

lemma fear_of_work_and_fear_of_a_loss_can_move_the_will_in_opposite_directions_toward_the_same_work:
  fixes fears avoids seeks :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "fears averse task" "fears prudent loss" "\<forall>p g. fears p g \<longrightarrow> avoids p g"
    "avoids prudent loss \<longrightarrow> seeks prudent task" "\<forall>p g. avoids p g \<longrightarrow> \<not> seeks p g"
  shows "(avoids averse task \<and> \<not> seeks averse task) \<and> (avoids prudent loss \<and> seeks prudent task) \<and> task \<noteq> loss"
  using assms by blast

lemma an_act_performed_with_reverent_fear_can_be_voluntary_and_depend_on_divine_assistance:
  fixes reverent operativeHere wills does sufficient :: "'p \<Rightarrow> bool"
  assumes "reverent p" "operativeHere p" "\<forall>x. operativeHere x \<longrightarrow> wills x \<and> does x" "\<forall>x. operativeHere x \<longrightarrow> \<not> sufficient x"
  shows "(reverent p \<and> wills p \<and> does p \<and> \<not> sufficient p) \<and> \<not> (\<forall>x. reverent x \<longrightarrow> \<not> does x) \<and>
    \<not> (\<forall>x. wills x \<longrightarrow> does x \<longrightarrow> sufficient x)"
  using assms by blast
end
