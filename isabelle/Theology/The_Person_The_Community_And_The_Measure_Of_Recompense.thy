theory The_Person_The_Community_And_The_Measure_Of_Recompense
  imports Moral_Imputation
begin

lemma a_harm_to_one_member_bears_on_two_distinct_claimants_in_justice:
  fixes member body :: "'party"
    and deed :: "'act"
    and part :: "'party \<Rightarrow> 'party \<Rightarrow> bool"
    and harms claim :: "'act \<Rightarrow> 'party \<Rightarrow> bool"
  assumes distinct: "member \<noteq> body"
    and injury: "harms deed member"
    and belongs: "part member body"
    and implication: "(\<forall> a p c. harms a p \<longrightarrow> part p c \<longrightarrow> harms a c)"
    and justice: "(\<forall> a p. harms a p \<longrightarrow> claim a p)"
  shows "(\<exists> p c. p \<noteq> c \<and> claim deed p \<and> claim deed c)"
proof -
 have both: "claim deed member \<and> claim deed body"
 by (rule injury_to_a_member_concerns_the_community[where member=part and injured=harms and owedRedress=claim and injuredPerson=member and community=body and deed=deed, OF injury belongs implication justice])
 show ?thesis using both distinct by blast
qed

lemma a_self_regarding_act_can_reach_another_through_membership_without_a_private_creditor:
  fixes agent polity :: "'party"
    and deed :: "'act"
    and member :: "'party \<Rightarrow> 'party \<Rightarrow> bool"
    and direct touches claim :: "'act \<Rightarrow> 'party \<Rightarrow> bool"
  assumes self: "direct deed agent"
    and alone: "(\<forall> p. direct deed p \<longrightarrow> p = agent)"
    and part: "member agent polity"
    and different: "agent \<noteq> polity"
    and redundance: "(\<forall> a p c. direct a p \<longrightarrow> member p c \<longrightarrow> touches a c)"
    and returnDue: "(\<forall> a c. touches a c \<longrightarrow> claim a c)"
  shows "(\<not> ((\<exists> p. direct deed p \<and> p \<noteq> agent))) \<and> ((\<exists> c. c \<noteq> agent \<and> \<not> direct deed c \<and> claim deed c))"
using assms by metis

lemma directing_a_work_to_the_whole_accounts_for_its_secondary_bearing_on_each_member:
  fixes polity member :: "'party"
    and act :: "'act"
    and belongs :: "'party \<Rightarrow> 'party \<Rightarrow> bool"
    and direct beneficiaries owed :: "'act \<Rightarrow> 'party \<Rightarrow> bool"
  assumes commonWork: "direct act polity"
    and participant: "belongs member polity"
    and reaches: "(\<forall> a c. direct a c \<longrightarrow> beneficiaries a c)"
    and participates: "(\<forall> a c p. beneficiaries a c \<longrightarrow> belongs p c \<longrightarrow> beneficiaries a p)"
    and recompense: "(\<forall> a p. beneficiaries a p \<longrightarrow> owed a p)"
  shows "owed act polity \<and> ((\<forall> p. belongs p polity \<longrightarrow> owed act p)) \<and> owed act member"
using assms by blast

lemma mastery_over_a_resource_can_coexist_with_a_duty_of_service_to_the_community:
  fixes agent polity :: "'party"
    and provision :: "'resource"
    and owns :: "'party \<Rightarrow> 'resource \<Rightarrow> bool"
    and entrusted misuses answerable :: "'party \<Rightarrow> 'resource \<Rightarrow> 'party \<Rightarrow> bool"
  assumes ownership: "owns agent provision"
    and service: "entrusted agent provision polity"
    and disposal: "misuses agent provision polity"
    and liability: "(\<forall> p r c. entrusted p r c \<longrightarrow> misuses p r c \<longrightarrow> answerable p r c)"
  shows "answerable agent provision polity \<and> \<not> ((\<forall> p r c. owns p r \<longrightarrow> \<not> answerable p r c))"
using assms by blast

lemma observing_or_violating_an_established_order_can_vary_while_the_divine_good_remains_unchanged:
  fixes obedience offense :: "'course"
    and perfection :: "'course \<Rightarrow> 'state"
    and keeps rendersHonor :: "'course \<Rightarrow> bool"
  assumes unchanged: "perfection obedience = perfection offense"
    and responses: "keeps obedience \<and> \<not> keeps offense"
    and orderOfHonor: "(\<forall> c. rendersHonor c \<longleftrightarrow> keeps c)"
  shows "(rendersHonor obedience \<and> \<not> rendersHonor offense) \<and> \<not> ((\<forall> a b. perfection a = perfection b \<longrightarrow> (rendersHonor a \<longleftrightarrow> rendersHonor b)))"
using assms by blast

lemma a_secondary_agent_can_be_moved_by_god_and_act_by_free_choice_in_the_same_deed:
  fixes human :: "'cause"
    and act :: "'act"
    and openCause :: "'cause \<Rightarrow> bool"
    and governs produces :: "'cause \<Rightarrow> 'act \<Rightarrow> bool"
    and contingent necessary :: "'act \<Rightarrow> bool"
    and chooses imputed :: "'cause \<Rightarrow> 'act \<Rightarrow> bool"
  assumes openWill: "openCause human"
    and moved: "governs human act"
    and exercise: "produces human act"
    and mode: "(\<forall> c a. openCause c \<longrightarrow> governs c a \<longrightarrow> produces c a \<longrightarrow> contingent a)"
    and incompatible: "(\<forall> a. contingent a \<longrightarrow> \<not> necessary a)"
    and ownChoice: "chooses human act"
    and responsibility: "(\<forall> c a. chooses c a \<longrightarrow> imputed c a)"
  shows "(governs human act \<and> contingent act \<and> \<not> necessary act) \<and> (imputed human act \<and> \<not> ((\<forall> c a. governs c a \<longrightarrow> \<not> imputed c a)))"
proof -
 have preserved: "contingent act \<and> \<not> necessary act"
 by (rule providence_preserves_contingent_agency[where openCause=openCause and governs=governs and produces=produces and contingent=contingent and necessary=necessary and will=human and deed=act, OF openWill moved exercise mode incompatible])
 show ?thesis using preserved moved ownChoice responsibility by blast
qed

lemma the_ruler_of_the_whole_judges_an_act_even_where_the_polity_has_no_corresponding_claim:
  fixes god :: "'ruler"
    and privateAct :: "'act"
    and governs cares :: "'ruler \<Rightarrow> bool"
    and concernsAll civic moral :: "'act \<Rightarrow> bool"
    and judges :: "'ruler \<Rightarrow> 'act \<Rightarrow> bool"
  assumes rule: "governs god"
    and care: "(\<forall> p. governs p \<longrightarrow> cares p)"
    and act: "moral privateAct"
    and universal: "(\<forall> a. moral a \<longrightarrow> concernsAll a)"
    and limited: "\<not> civic privateAct"
    and justice: "(\<forall> p a. cares p \<longrightarrow> concernsAll a \<longrightarrow> judges p a)"
  shows "(judges god privateAct \<and> \<not> civic privateAct) \<and> \<not> ((\<forall> a. judges god a \<longrightarrow> civic a))"
proof -
 have whole: "concernsAll privateAct" using universal act by blast
 have j: "judges god privateAct" by (rule divine_government_and_moral_recompense[where governs=governs and cares=cares and affectsCommon=concernsAll and judges=judges and god=god and act=privateAct, OF rule care whole justice])
 show ?thesis using j limited by blast
qed

lemma failure_to_refer_a_deed_to_god_can_itself_violate_the_order_owed_to_the_ultimate_end:
  fixes offense :: "'act"
    and due referred referable honors :: "'act \<Rightarrow> bool"
  assumes allDue: "(\<forall> a. due a)"
    and badEnd: "\<not> referable offense"
    and condition: "(\<forall> a. referred a \<longrightarrow> referable a)"
    and standard: "(\<forall> a. due a \<longrightarrow> honors a \<longrightarrow> referred a)"
  shows "(due offense \<and> \<not> referred offense \<and> \<not> honors offense) \<and> \<not> ((\<forall> a. due a \<longrightarrow> referred a))"
using assms by blast

end
