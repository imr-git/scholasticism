theory When_A_Fault_Is_Also_Called_A_Penalty
  imports Lombard_Fault_Punishment_And_Authorship_Arguments The_Three_Orders_And_The_Debt_Of_Punishment
begin

lemma identifying_every_penalty_with_what_improves_the_wrongdoer_excludes_fault_as_penalty_only_with_that_restriction_on_the_beneficiary:
  fixes laterFault :: "'a"
    and directlyImproves penal :: "'a \<Rightarrow> bool"
  assumes "\<not> directlyImproves laterFault"
    "\<forall> a. penal a \<longrightarrow> directlyImproves a"
  shows "\<not> penal laterFault"
  using assms by blast

lemma a_witness_can_be_deterred_by_anothers_fall_even_if_that_fall_fails_to_correct_the_person_who_fell:
  fixes witness wrongdoer :: "'p"
    and sees learns amended :: "'p \<Rightarrow> bool"
  assumes "sees witness"
    "\<forall> p. sees p \<longrightarrow> learns p"
    "\<not> amended wrongdoer"
  shows "(learns witness \<and> \<not> amended wrongdoer) \<and> \<not> (\<forall> p. learns p \<longrightarrow> amended wrongdoer)"
  using assms by blast

lemma a_fault_excluded_from_divine_authorship_cannot_itself_be_identified_with_a_just_divine_judgment:
  fixes fault :: "'e"
    and fromGod justSentence :: "'e \<Rightarrow> bool"
  assumes "\<not> fromGod fault"
    "\<forall> e. justSentence e \<longrightarrow> fromGod e"
  shows "\<not> justSentence fault"
  using assms by blast

lemma excluding_authorship_of_the_wrongful_act_leaves_open_its_connection_with_an_unwanted_consequence_under_another_description:
  fixes wrong verdict87 :: "'e"
    and fromGod justPenalty :: "'e \<Rightarrow> bool"
    and related :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> fromGod wrong"
    "justPenalty verdict87"
    "\<forall> e. justPenalty e \<longrightarrow> fromGod e"
    "related wrong verdict87"
  shows "(\<not> justPenalty wrong \<and> related wrong verdict87) \<and> verdict87 \<noteq> wrong"
  using assms by blast

lemma under_one_description_an_act_cannot_both_proceed_from_the_will_and_be_contrary_to_that_same_willing:
  fixes fault :: "'a"
    and chosen penalInSameRespect :: "'a \<Rightarrow> bool"
  assumes "chosen fault"
    "\<forall> a. penalInSameRespect a \<longrightarrow> \<not> chosen a"
  shows "\<not> penalInSameRespect fault"
  using assms by blast

lemma gregorys_theft_between_coveting_and_perjury_supplies_a_case_of_a_fault_called_penal_for_a_different_fault:
  fixes desire theft perjury :: "'f"
    and time :: "'f \<Rightarrow> nat"
    and leads penaltyOf conceals :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and culpable :: "'f \<Rightarrow> bool"
  assumes "leads desire theft \<and> leads theft perjury"
    "\<forall> x y. leads x y \<longrightarrow> time x < time y"
    "\<forall> x y. leads x y \<longrightarrow> penaltyOf y x"
    "conceals perjury theft"
    "culpable theft"
  shows "(culpable theft \<and> penaltyOf theft desire \<and> leads theft perjury) \<and> \<not> leads perjury theft"
proof -
 note h = the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment[where desire=desire and theft=theft and perjury=perjury and time=time and leads=leads and penaltyOf=penaltyOf and conceals=conceals, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma a_chosen_act_can_be_penal_through_the_removal_of_a_restraint_the_burden_of_its_execution_or_an_unwanted_effect:
  fixes prior act :: "'a"
    and hardship outcome :: "'e"
    and removedAid occasion chosen :: "'a \<Rightarrow> bool"
    and effectOf :: "'e \<Rightarrow> 'a \<Rightarrow> bool"
    and unwanted penal :: "'e \<Rightarrow> bool"
  assumes "removedAid prior"
    "\<forall> x. removedAid x \<longrightarrow> occasion act"
    "chosen act"
    "effectOf hardship act \<and> unwanted hardship"
    "effectOf outcome act \<and> unwanted outcome"
    "\<forall> y x. effectOf y x \<longrightarrow> unwanted y \<longrightarrow> penal y"
  shows "occasion act \<and> chosen act \<and> penal hardship \<and> penal outcome"
proof -
 have h1: "effectOf hardship act" and h2: "unwanted hardship" and s1: "effectOf outcome act" and s2: "unwanted outcome" using assms(4,5) by blast+
 note h = an_unwanted_effect_can_be_penal_while_the_act_is_chosen[where chosen=chosen and effectOf=effectOf and unwanted=unwanted and penal=penal and a=act and e=hardship, OF assms(3) h1 h2 assms(6)]
 note s = an_unwanted_effect_can_be_penal_while_the_act_is_chosen[where chosen=chosen and effectOf=effectOf and unwanted=unwanted and penal=penal and a=act and e=outcome, OF assms(3) s1 s2 assms(6)]
 from h s assms(1,2) show ?thesis by blast
qed

end
