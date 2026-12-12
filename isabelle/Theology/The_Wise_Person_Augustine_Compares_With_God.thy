theory The_Wise_Person_Augustine_Compares_With_God
  imports Lombard_First_Evil_And_Privation_Arguments The_Watchmans_Obligation_And_The_Referents_Of_A_Prophetic_Judgment
begin

lemma augustines_argument_from_a_wise_agent_excludes_authorship_of_the_fault_in_hardening_without_excluding_a_judgment_upon_it:
  fixes wise god :: "'a"
    and introducesDecline willsDecline capableOfFault withholdsInJudgment :: "'a \<Rightarrow> bool"
    and atLeastAsFreeOfFault :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<not> capableOfFault wise"
    "atLeastAsFreeOfFault god wise"
    "\<forall> x y. atLeastAsFreeOfFault x y \<longrightarrow> capableOfFault x \<longrightarrow> capableOfFault y"
    "\<forall> x. introducesDecline x \<longrightarrow> capableOfFault x"
    "\<forall> x. introducesDecline x \<longleftrightarrow> willsDecline x"
    "\<exists> x. willsDecline x"
    "withholdsInJudgment god"
  shows "(\<not> introducesDecline god \<and> (\<exists> x. x \<noteq> god \<and> willsDecline x)) \<and> (withholdsInJudgment god \<and> \<not> willsDecline god) \<and> \<not> (\<forall> x. withholdsInJudgment x \<longrightarrow> introducesDecline x)"
proof -
  note h = augustines_comparison_with_a_wise_person_rules_out_attributing_the_fault_that_worsens_a_person_to_the_divine_will[where wise=wise and god=god and introducesDecline=introducesDecline and willsDecline=willsDecline and capableOfFault=capableOfFault and atLeastAsFreeOfFault=atLeastAsFreeOfFault, OF assms(1-6)]
  from h assms(7) show ?thesis by blast
qed

end
