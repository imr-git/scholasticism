theory Apprehension_And_Fruition
  imports Sense_And_Beatitude
begin

lemma peace_can_precede_attainment_as_freedom_from_obstacles_and_follow_it_as_repose:
  fixes open_way attained rests :: "'s \<Rightarrow> bool" and before after :: "'s"
  assumes "open_way before" "\<not> attained before" "attained after" "\<And>s. attained s \<Longrightarrow> rests s"
  shows "(\<exists>s. open_way s \<and> \<not> attained s) \<and> rests after \<and> \<not> (\<forall>s. open_way s \<longrightarrow> attained s)" using assms by blast

lemma the_first_object_of_a_power_cannot_be_its_elicited_act_under_the_order_of_objects:
  fixes end_good :: "'g" and elicited :: "'g \<Rightarrow> bool" and prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<And>a. elicited a \<Longrightarrow> \<exists>x. prior x a" "\<not> (\<exists>x. prior x end_good)"
  shows "\<not> elicited end_good" using assms by blast

lemma appetitive_initiative_is_compatible_with_prior_apprehension_and_subsequent_fruition:
  fixes apprehension desire acquisition joy :: "'e" and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "before apprehension desire" "before desire acquisition" "before acquisition joy"
    "\<And>x y z. before x y \<Longrightarrow> before y z \<Longrightarrow> before x z" "\<And>x. \<not> before x x"
  shows "before apprehension acquisition \<and> before desire joy \<and> acquisition \<noteq> joy" using assms by metis

lemma loves_priority_in_moving_and_knowledges_priority_in_attaining_can_coexist:
  fixes p :: "'p" and god :: "'g" and loves knows :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and moves_more :: bool
  assumes "loves p god" "\<And>x g. loves x g \<Longrightarrow> knows x g" "moves_more"
  shows "moves_more \<and> knows p god \<and> \<not> (loves p god \<and> \<not> knows p god)" using assms by blast

lemma a_rightly_willed_but_absent_good_distinguishes_approach_from_attainment:
  fixes p :: "'p" and wanted :: "'g" and wills possesses :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and right_will happy :: "'p \<Rightarrow> bool"
  assumes "right_will p" "wills p wanted" "\<not> possesses p wanted" "\<And>x g. happy x \<Longrightarrow> wills x g \<Longrightarrow> possesses x g"
  shows "right_will p \<and> \<not> happy p \<and> \<not> (\<forall>x. right_will x \<longrightarrow> happy x)" using assms by blast

lemma johns_account_of_life_and_the_identification_of_the_end_require_intellectual_knowledge:
  fixes eternal knows attained intellectual :: "'p \<Rightarrow> bool" and p :: "'p"
  assumes "\<And>x. attained x \<Longrightarrow> eternal x" "\<And>x. eternal x \<Longrightarrow> knows x" "\<And>x. knows x \<Longrightarrow> intellectual x" "attained p"
  shows "knows p \<and> intellectual p" using assms by blast

lemma the_example_of_money_supplies_a_counterexample_to_acquisition_by_desire_alone:
  fixes start finish :: "'s" and desires holds rejoices :: "'s \<Rightarrow> bool"
  assumes "desires start" "\<not> holds start" "holds finish" "rejoices finish" "\<And>s. rejoices s \<Longrightarrow> holds s"
  shows "\<not> (\<forall>s. desires s \<longrightarrow> holds s) \<and> \<not> rejoices start \<and> holds finish \<and> rejoices finish" using assms by blast

lemma intellectual_acquisition_and_consequent_joy_have_distinct_formal_roles:
  fixes act joy :: "'a" and intellectual desire delight brings presupposes :: "'a \<Rightarrow> bool" and follows :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes division: "intellectual act \<or> desire act \<or> delight act" and absent: "\<forall>x. desire x \<longrightarrow> \<not> brings x"
    and enjoyment: "\<forall>x. delight x \<longrightarrow> presupposes x" and prior: "\<forall>x. presupposes x \<longrightarrow> \<not> brings x" and attains: "brings act"
    and result: "follows joy act" and asymmetry: "\<And>x y. follows x y \<Longrightarrow> \<not> follows y x"
  shows "intellectual act \<and> joy \<noteq> act"
proof
  show "intellectual act" by (rule attainment_precedes_delight[where intellectual=intellectual and desire=desire and
    delight=delight and bringsPresent=brings and presupposes=presupposes and a=act, OF division absent enjoyment prior attains])
  show "joy \<noteq> act" by (rule delight_follows_possession[where follows=follows and delight=joy and possession=act, OF result asymmetry])
qed

lemma the_same_two_operations_can_have_opposite_ranks_in_moving_and_attaining:
  shows "\<exists>love knowledge :: bool. \<exists>moves_first attains_first :: bool \<Rightarrow> bool \<Rightarrow> bool.
    moves_first love knowledge \<and> attains_first knowledge love \<and>
    (\<forall>x y. moves_first x y \<longrightarrow> \<not> moves_first y x) \<and> (\<forall>x y. attains_first x y \<longrightarrow> \<not> attains_first y x) \<and> \<not> attains_first love knowledge"
  by (rule exI[of _ True], rule exI[of _ False], rule exI[of _ "\<lambda>x y. x \<and> \<not> y"], rule exI[of _ "\<lambda>x y. \<not> x \<and> y"], blast)

lemma classification_from_a_terminus_can_include_an_inclination_short_of_possession:
  fixes movement :: "'a" and good :: "'g" and tends :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and held perfective :: "'g \<Rightarrow> bool" and reckoned :: "'a \<Rightarrow> bool"
  assumes "tends movement good" "perfective good" "\<not> held good" "\<And>a g. tends a g \<Longrightarrow> perfective g \<Longrightarrow> reckoned a"
  shows "reckoned movement \<and> \<not> (\<forall>a g. reckoned a \<longrightarrow> tends a g \<longrightarrow> held g)" using assms by blast

end
