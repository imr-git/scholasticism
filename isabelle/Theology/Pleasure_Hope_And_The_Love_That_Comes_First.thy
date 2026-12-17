theory Pleasure_Hope_And_The_Love_That_Comes_First
  imports Moral_Love_Causes
begin

lemma neither_a_movement_nor_a_repose_can_precede_every_love:
  fixes love movement rest :: "'a \<Rightarrow> bool" and before :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes division: "movement p \<or> rest p"
    and motionGround: "\<And>a. movement a \<Longrightarrow> \<exists>l. love l \<and> before l a"
    and restGround: "\<And>a. rest a \<Longrightarrow> \<exists>l. love l \<and> before l a"
    and strict: "\<forall>a b. before a b \<longrightarrow> \<not> before b a"
  shows "\<exists>l. love l \<and> before l p \<and> \<not> (\<forall>v. love v \<longrightarrow> before p v)"
proof -
  from division motionGround restGround have earlier: "\<exists>l. love l \<and> before l p" by blast
  have no: "\<not> (\<forall>v. love v \<longrightarrow> before p v)" by (rule another_passion_cannot_originate_all_love
    [where love=love and prior=before and passion=p, OF earlier strict])
  from earlier no show ?thesis by blast
qed

lemma pleasure_can_mediate_between_two_distinct_occurrences_of_love:
  fixes love :: "'a \<Rightarrow> bool" and before :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "love first \<and> love later" "before first pleasure \<and> before pleasure later"
    "\<And>a b c. before a b \<Longrightarrow> before b c \<Longrightarrow> before a c" "\<And>a. \<not> before a a"
  shows "(love first \<and> love later \<and> before first later) \<and> first \<noteq> later"
  using assms by blast

lemma desire_for_money_can_explain_a_new_love_for_its_giver:
  fixes desired lovedFirst lovedLater :: "'a \<Rightarrow> bool" and supplies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "money \<noteq> giver" "desired money" "supplies giver money"
    "\<And>g. desired g \<Longrightarrow> lovedFirst g" "\<And>p g. supplies p g \<Longrightarrow> desired g \<Longrightarrow> lovedLater p"
  shows "\<exists>g p. g \<noteq> p \<and> lovedFirst g \<and> desired g \<and> lovedLater p"
  using assms by blast

lemma either_effect_of_hope_can_strengthen_an_affection_already_present:
  fixes hoped alreadyLoved pleases desireStrengthened :: "'g \<Rightarrow> bool" and initial finalStrength :: "'g \<Rightarrow> nat"
  assumes "hoped good" "\<And>g. hoped g \<Longrightarrow> alreadyLoved g" "pleases good \<or> desireStrengthened good"
    "\<And>g. pleases g \<Longrightarrow> initial g < finalStrength g" "\<And>g. desireStrengthened g \<Longrightarrow> initial g < finalStrength g"
  shows "alreadyLoved good \<and> initial good < finalStrength good \<and> initial good \<noteq> finalStrength good"
proof -
  have old: "alreadyLoved good" by (rule assms(2)[OF assms(1)])
  have inc: "initial good < finalStrength good" using assms(3-5) by blast
  from old inc less_imp_neq[OF inc] show ?thesis by simp
qed

end
