theory Continence_And_Will
  imports Kinds_And_Objects_Of_Sexual_Wrong
begin

lemma self_command_can_be_praiseworthy_while_unruly_desire_remains:
  fixes resistsUnrulyDesire praiseworthy fullyOrderedAppetite :: "'a \<Rightarrow> bool"
    and struggle :: "'a"
  assumes "resistsUnrulyDesire struggle"
    "\<forall> a. resistsUnrulyDesire a \<longrightarrow> praiseworthy a"
    "\<not> fullyOrderedAppetite struggle"
  shows "\<exists> a. praiseworthy a \<and> \<not> fullyOrderedAppetite a"
  using assms by blast

lemma restraint_properly_concerns_a_passion_moving_toward_an_object:
  fixes repelsFromGood drawsTowardPleasure continenceInStrictMatter :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "repelsFromGood fear"
    "\<not> drawsTowardPleasure fear"
    "\<forall> a. continenceInStrictMatter a \<longrightarrow> drawsTowardPleasure a"
  shows "\<exists> a. repelsFromGood a \<and> \<not> continenceInStrictMatter a"
  using assms by blast

record deliberate_choice_case =
  sees_reason_to_resist :: bool
  has_contrary_appetite :: bool
  chooses_resistance :: bool
lemma reason_and_appetite_can_agree_between_cases_while_choice_differs:
  "\<exists>(a :: deliberate_choice_case) (b :: deliberate_choice_case). sees_reason_to_resist a \<and> sees_reason_to_resist b \<and>
    has_contrary_appetite a \<and> has_contrary_appetite b \<and> chooses_resistance a \<noteq> chooses_resistance b"
  apply (rule exI[where x="\<lparr>sees_reason_to_resist = True, has_contrary_appetite = True, chooses_resistance = True\<rparr>"])
  apply (rule exI[where x="\<lparr>sees_reason_to_resist = True, has_contrary_appetite = True, chooses_resistance = False\<rparr>"])
  by simp

lemma temperance_adds_an_ordering_of_appetite_to_the_good_choice:
  fixes choosesRight orderedAppetite fullyTemperate :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "choosesRight resistance"
    "\<not> orderedAppetite resistance"
    "\<forall> a. fullyTemperate a \<longrightarrow> orderedAppetite a"
  shows "\<exists> a. choosesRight a \<and> \<not> fullyTemperate a"
  using assms by blast

end
