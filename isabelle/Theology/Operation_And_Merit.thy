theory Operation_And_Merit
  imports Being_And_Will Head_And_Members Moral_Merit Passions_In_Christ
begin

lemma distinct_proper_operations_concur_in_one_work:
  assumes "\<And>n. form (proper n) = n" "human \<noteq> divine" "contributes (proper divine) work"
    "uses (proper divine) (proper human)"
    "\<And>a b e. uses a b \<Longrightarrow> contributes a e \<Longrightarrow> contributes b e"
  shows "proper human \<noteq> proper divine \<and> contributes (proper human) work \<and> contributes (proper divine) work"
  using assms by metis

lemma shared_divine_action_distinguishes_it_from_a_willed_human_action:
  assumes "shares cure" "\<not> shares touch" "wills touch"
  shows "cure \<noteq> touch \<and> wills touch" using assms by auto

lemma a_common_effect_does_not_identify_the_immediate_effects:
  assumes "immediate touch = contact" "immediate heal = health" "contact \<noteq> health"
    "serves touch health" "\<And>a. serves a (immediate a)"
  shows "touch \<noteq> heal \<and> (\<exists>e. serves touch e \<and> serves heal e)" using assms by metis

lemma one_bearer_and_one_being_allow_two_kinds_of_operation:
  "\<exists>(agent :: bool \<Rightarrow> unit) (being :: unit \<Rightarrow> unit) (kind :: bool \<Rightarrow> bool).
   agent True = agent False \<and> being (agent True) = being (agent False) \<and> kind True \<noteq> kind False"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ id], rule exI[of _ id]) simp

lemma one_first_principle_can_order_acts_with_distinct_objects:
  assumes "\<And>x. human_act x \<Longrightarrow> principle x = reason" "human_act a" "human_act b" "object a \<noteq> object b"
  shows "a \<noteq> b \<and> principle a = principle b" using assms by auto

lemma permitting_digestion_does_not_make_it_a_deliberate_act:
  assumes "vegetative digestion" "permitted digestion"
    "\<And>a. vegetative a \<Longrightarrow> \<not> directly_directed a" "\<And>a. strictly_human a \<Longrightarrow> directly_directed a"
  shows "permitted digestion \<and> \<not> strictly_human digestion" using assms by blast

lemma different_organs_do_not_force_two_governing_principles:
  "\<exists>(organ :: bool \<Rightarrow> bool) (governor :: bool \<Rightarrow> unit).
    organ True \<noteq> organ False \<and> governor True = governor False"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>_. ()"]) simp

lemma bodily_glory_can_be_merited_alongside_an_unmerited_good:
  assumes obedient: "free_work act" and ordinance: "assigned act body"
    and justice: "\<forall>a g. free_work a \<longrightarrow> assigned a g \<longrightarrow> merit a g"
    and future: "\<And>a g. merit a g \<Longrightarrow> \<exists>t. \<not> has t g" and prior: "\<And>t. has t prior"
  shows "merit act body \<and> \<not> merit act prior \<and> body \<noteq> prior"
proof -
  have reward: "merit act body" by (rule merit_before_god_presupposes_divine_ordination[OF obedient ordinance justice])
  from prior future have "\<not> merit act prior" by blast
  with reward show ?thesis by auto
qed

lemma the_cost_of_initial_lack_limits_the_goods_received_by_merit:
  fixes loss :: "'g \<Rightarrow> nat"
  assumes "gain < loss essential" "loss bodily < gain" "ordinary bodily"
    "\<And>g. gain < loss g \<Longrightarrow> \<not> earned g" "\<And>g. ordinary g \<Longrightarrow> loss g < gain \<Longrightarrow> earned g"
  shows "\<not> earned essential \<and> earned bodily" using assms by blast

lemma bodily_exercise_explains_why_a_bodily_reward_falls_under_merit:
  assumes embodied: "enacted_in_body act" and free: "free_work act"
    and ordinance: "\<And>a. enacted_in_body a \<Longrightarrow> assigned a glory"
    and justice: "\<forall>a g. free_work a \<longrightarrow> assigned a g \<longrightarrow> merit a g"
  shows "merit act glory"
  by (rule merit_before_god_presupposes_divine_ordination[OF free ordinance[OF embodied] justice])

lemma one_manifestation_benefits_the_knower_and_represents_the_known:
  assumes "known_by christ disciple" "\<And>d. known_by christ d \<Longrightarrow> perfects d"
    "\<And>p d. known_by p d \<Longrightarrow> manifest_in p d"
  shows "perfects disciple \<and> manifest_in christ disciple" using assms by blast

lemma the_heads_merit_reaches_his_members:
  assumes own: "perfects grace" and full: "eminent grace"
    and influx: "\<And>g. perfects g \<Longrightarrow> eminent g \<Longrightarrow> \<forall>m. member m \<longrightarrow> communicates g m"
    and head: "\<And>m. member m \<Longrightarrow> communicates grace m \<Longrightarrow> benefits act m"
  shows "perfects grace \<and> (\<forall>p. member p \<longrightarrow> benefits act p)"
proof -
  have "\<exists>one. one = grace \<and> perfects one \<and> (\<forall>m. member m \<longrightarrow> communicates one m)"
    by (rule one_habit_with_personal_and_communicative_effects[where g=grace and perfects=perfects and eminent=eminent and gives="\<lambda>g m. member m \<longrightarrow> communicates g m"]) (use own full influx in auto)
  with head show ?thesis by blast
qed

lemma natural_and_spiritual_headship_use_different_bonds:
  assumes "\<And>x. descends x \<Longrightarrow> affected x" "\<And>x. receives x \<Longrightarrow> regenerated x"
    "descends p" "\<not> regenerated p"
  shows "affected p \<and> \<not> receives p" using assms by blast

lemma receiving_a_gift_does_not_confer_headship:
  "\<exists>gives :: bool \<Rightarrow> bool \<Rightarrow> bool. gives True False \<and> \<not> (\<exists>p. gives False p)"
  by (rule exI[of _ "\<lambda>giver receiver. giver \<and> \<not> receiver"]) simp

lemma a_reward_due_to_the_head_can_be_gratuitous_to_the_member:
  assumes "regenerated p" "\<And>x. regenerated x \<Longrightarrow> member x"
    "\<And>x. member x \<Longrightarrow> receives x" "\<And>x. regenerated x \<Longrightarrow> gifted x"
  shows "receives p \<and> gifted p" using assms by blast

lemma fruition_and_meritorious_charity_can_have_different_objects:
  assumes sight: "enjoys vision" and attainment: "\<And>g. enjoys g \<Longrightarrow> possesses g"
    and way: "tends glory" and outstanding: "\<And>g. tends g \<Longrightarrow> \<not> possesses g"
    and charity: "\<And>g. tends g \<Longrightarrow> assigned act g" and free: "free_work act"
    and justice: "\<forall>a g. free_work a \<longrightarrow> assigned a g \<longrightarrow> merit a g"
  shows "possesses vision \<and> merit act glory \<and> vision \<noteq> glory"
proof -
  have division: "possesses vision \<and> tends glory \<and> vision \<noteq> glory"
    by (rule attained_vision_and_bodily_glory_still_to_come[where vision=vision and glory=glory and enjoys=enjoys and possesses=possesses and tends=tends]) (use sight attainment way outstanding in auto)
  have reward: "merit act glory"
    by (rule merit_before_god_presupposes_divine_ordination[OF free charity[OF way] justice])
  from division reward show ?thesis by blast
qed

end
