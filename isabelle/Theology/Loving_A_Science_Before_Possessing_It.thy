theory Loving_A_Science_Before_Possessing_It
  imports Moral_Love_Causes Three_Ways_Of_Loving_A_Good
begin

lemma both_seeing_and_contemplating_can_present_the_good_to_an_elicited_love:
  fixes loves presented apprehends :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes obj: "\<forall>x y. loves x y \<longrightarrow> presented x y" and presentation: "\<forall>x y. presented x y \<longrightarrow> apprehends x y"
    and sensible: "loves s visible" and spiritual: "loves s intelligible"
  shows "apprehends s visible \<and> apprehends s intelligible"
proof -
  have requirement: "loves s g \<Longrightarrow> apprehends s g" for g
  proof (rule ccontr)
    assume h: "loves s g" and unknown: "\<not> apprehends s g"
    have "\<not> loves s g" by (rule knowledge_required_for_elicited_love[where loves=loves and presented=presented
      and apprehended=apprehends and p=s and g=g, OF obj presentation unknown])
    with h show False by contradiction
  qed
  show ?thesis using requirement[OF sensible] requirement[OF spiritual] by blast
qed

datatype first_acquaintance = GeneralAccount | KnownEffect | TestimonyOfPraise

lemma any_of_the_three_initial_routes_to_a_science_can_leave_the_inquirer_without_mastery:
  fixes encounters :: "first_acquaintance \<Rightarrow> 'd \<Rightarrow> bool" and someKnowledge mastery possesses :: "'d \<Rightarrow> bool"
  assumes "encounters route rhetoric" "\<And>r d. encounters r d \<Longrightarrow> someKnowledge d"
    "\<not> mastery rhetoric" "\<And>d. possesses d \<longleftrightarrow> mastery d"
  shows "(someKnowledge rhetoric \<and> \<not> possesses rhetoric) \<and> \<not> (\<forall>d. someKnowledge d \<longrightarrow> possesses d)"
  using assms by blast

lemma loving_the_discipline_itself_can_precede_an_account_of_each_of_its_powers:
  fixes knows belongs :: "'f \<Rightarrow> bool"
  assumes "lovesDiscipline" "knows persuasion \<and> belongs persuasion" "belongs technique \<and> \<not> knows technique"
  shows "(lovesDiscipline \<and> (\<exists>f. belongs f \<and> knows f)) \<and> (\<not> (\<forall>f. belongs f \<longrightarrow> knows f) \<and> persuasion \<noteq> technique)"
  using assms by blast

lemma loving_god_himself_on_mediated_knowledge_does_not_entail_vision_of_his_essence:
  fixes loves knowsByEffects seesEssence :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "loves pilgrim god" "knowsByEffects pilgrim god" "\<not> seesEssence pilgrim god"
  shows "(\<exists>g. loves pilgrim g \<and> knowsByEffects pilgrim g \<and> \<not> seesEssence pilgrim g) \<and>
    \<not> (\<forall>p g. loves p g \<longrightarrow> seesEssence p g)"
  using assms by blast

lemma a_natural_love_can_depend_on_knowledge_in_another_subject:
  fixes fits knows naturallyLoves :: "'b \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fits body e" "\<forall>b g. fits b g \<longrightarrow> knows author g" "\<forall>b g. fits b g \<longrightarrow> naturallyLoves b g"
    "\<not> knows body e" "\<not> vegetative body"
  shows "naturallyLoves body e \<and> (\<exists>b. b \<noteq> body \<and> knows b e) \<and> \<not> (\<forall>b g. naturallyLoves b g \<longrightarrow> knows b g)"
proof -
  have witness: "(naturallyLoves body e \<and> knows author e \<and> \<not> knows body e) \<and>
    \<not> (\<forall>b g. naturallyLoves b g \<longrightarrow> vegetative b) \<and> body \<noteq> author"
    by (rule an_inanimate_inclination_can_have_a_known_end_without_knowledge_in_the_inclined_thing
      [where fits=fits and knows=knows and naturallyLoves=naturallyLoves and vegetative=vegetative
       and body=body and place=e and author=author, OF assms])
  from witness have love: "naturallyLoves body e" and unknown: "\<not> knows body e"
    and author: "knows author e" and distinct: "author \<noteq> body" by auto
  have other: "\<exists>b. b \<noteq> body \<and> knows b e" using distinct author by (intro exI[of _ author]) simp
  show ?thesis using love unknown other by blast
qed

datatype rhetorical_feature = PersuasionEnd | EnthymemeTechnique

lemma knowledge_of_rhetorics_end_leaves_a_particular_technique_to_be_learned:
  defines "knows \<equiv> \<lambda>f. f = PersuasionEnd" and "belongs \<equiv> \<lambda>f :: rhetorical_feature. True"
  shows "(\<exists>f. belongs f \<and> knows f) \<and> \<not> (\<forall>f. belongs f \<longrightarrow> knows f)"
proof -
  have first: "belongs PersuasionEnd \<and> knows PersuasionEnd" by (simp add: knows_def belongs_def)
  have second: "belongs EnthymemeTechnique \<and> \<not> knows EnthymemeTechnique" by (simp add: knows_def belongs_def)
  from first second show ?thesis by blast
qed

end
