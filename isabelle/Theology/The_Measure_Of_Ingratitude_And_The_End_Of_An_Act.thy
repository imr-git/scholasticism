theory The_Measure_Of_Ingratitude_And_The_End_Of_An_Act
  imports Ingratitude_And_Return The_Rational_Principle_And_The_Species_Of_The_Act The_Form_Of_A_Benefit_And_Four_Ways_Of_Opposing_It
begin

lemma the_claim_of_equal_new_and_old_debt_requires_equality_at_every_step_from_the_size_of_the_pardon:
  fixes former gift ingratitude present :: "'w"
  assumes "gift = former"
    "ingratitude = gift"
    "present = ingratitude"
  shows "present = former"
  using assms by blast

lemma two_recipients_of_one_gift_can_incur_unequal_aggravation_if_they_show_unequal_contempt:
  fixes one other :: "'r"
    and benefit :: "'r \<Rightarrow> 'g"
    and burden :: "'r \<Rightarrow> 'w"
  assumes "benefit one = benefit other"
    "burden one \<noteq> burden other"
  shows "\<not> (\<exists> k. \<forall> p. burden p = k (benefit p))"
  using assms by metis

lemma the_inference_from_a_freed_servants_case_needs_a_comparison_principle_for_the_resulting_liability:
  fixes human divine :: "'c"
    and graver incurred former :: "'c \<Rightarrow> bool"
  assumes "incurred human \<and> former human"
    "graver divine"
    "\<forall> c. incurred human \<longrightarrow> former human \<longrightarrow> graver c \<longrightarrow> former c"
  shows "former divine"
  using assms by blast

lemma a_gravity_condition_in_the_freed_persons_case_prevents_extending_the_example_to_every_ingratitude:
  fixes slight :: "'a"
    and ungrateful grave losesFreedom :: "'a \<Rightarrow> bool"
  assumes "ungrateful slight \<and> \<not> grave slight"
    "\<forall> a. losesFreedom a \<longrightarrow> grave a"
  shows "ungrateful slight \<and> \<not> losesFreedom slight \<and> \<not> (\<forall> a. ungrateful a \<longrightarrow> losesFreedom a)"
  using assms by blast

lemma reading_the_whole_debt_in_matthew_as_the_selfsame_measure_yields_the_objections_equality:
  fixes demanded old newDebt :: "'w"
  assumes "newDebt = demanded"
    "demanded = old"
  shows "newDebt = old"
  using assms by blast

lemma proportion_to_the_current_wrong_can_yield_a_lighter_liability_than_that_of_a_former_wrong:
  fixes later former :: "'a"
    and lighter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and due :: "'a \<Rightarrow> nat"
  assumes "lighter later former"
    "\<forall> a c. lighter a c \<longrightarrow> due a < due c"
  shows "due later \<noteq> due former"
  by (rule the_measure_of_later_ingratitude_need_not_equal_the_entire_earlier_debt, rule assms(2)[rule_format], rule assms(1))

lemma proportional_growth_with_a_larger_gift_and_variation_at_the_same_gift_exclude_an_absolute_measure_from_the_prior_debt_alone:
  fixes small large :: "'g"
    and slight serious :: "'c"
    and due :: "'g \<Rightarrow> 'c \<Rightarrow> nat"
    and greaterGift :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "greaterGift large small"
    "\<forall> a c x. greaterGift a c \<longrightarrow> due c x < due a x"
    "due small slight \<noteq> due small serious"
  shows "due small slight < due large slight \<and> \<not> (\<exists> k. \<forall> a x. due a x = k a)"
  using assms by metis

lemma the_whole_debt_can_enter_the_comparison_even_when_the_amount_demanded_differs_from_its_old_value:
  fixes old :: "'d"
    and considered :: "'d \<Rightarrow> bool"
    and dueBefore dueNow :: "'d \<Rightarrow> nat"
  assumes "considered old"
    "dueNow old < dueBefore old"
  shows "considered old \<and> \<not> (\<forall> d. considered d \<longrightarrow> dueNow d = dueBefore d)"
  using assms by auto

lemma reciprocity_under_justice_can_specify_the_object_of_an_ungrateful_refusal:
  fixes refusal :: "'a"
    and violates opposes faulty :: "'a \<Rightarrow> bool"
  assumes "violates refusal"
    "\<forall> a. violates a \<longrightarrow> opposes a"
    "\<forall> a. opposes a \<longrightarrow> faulty a"
  shows "violates refusal \<and> faulty refusal"
proof -
  have h: "\<forall>a. violates a \<longrightarrow> faulty a" by (rule a_violation_of_the_debt_of_gratitude_can_be_a_moral_fault[where violatesGratitude=violates and opposesVirtue=opposes and moralFault=faulty, OF assms(2,3)])
  with assms(1) show ?thesis by blast
qed

lemma ciceros_distinct_virtue_of_gratitude_can_specify_the_vice_which_deliberately_opposes_it:
  fixes gratitude refusal :: "'v"
    and specialVirtue specialVice :: "'v \<Rightarrow> bool"
    and opposed :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "specialVirtue gratitude"
    "opposed refusal gratitude"
    "\<forall> a v. opposed a v \<longrightarrow> specialVirtue v \<longrightarrow> specialVice a"
  shows "specialVice refusal"
  using assms by blast

lemma reasoning_back_from_an_effect_of_ingratitude_depends_on_taking_that_effect_as_specific:
  fixes ingratitude :: "'c"
    and returnOfDebt :: "'e"
    and causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and specificCause :: "'c \<Rightarrow> bool"
    and properEffect :: "'e \<Rightarrow> bool"
  assumes "causes ingratitude returnOfDebt"
    "properEffect returnOfDebt"
    "\<forall> c e. causes c e \<longrightarrow> properEffect e \<longrightarrow> specificCause c"
  shows "specificCause ingratitude"
  using assms by blast

lemma ingratitude_consequent_upon_every_mortal_fault_is_more_extensive_than_intended_contempt:
  fixes deed :: "'a"
    and afterBenefit aimsAtContempt commonIngratitude specialIngratitude :: "'a \<Rightarrow> bool"
  assumes "afterBenefit deed"
    "\<not> aimsAtContempt deed"
    "\<forall> a. afterBenefit a \<longrightarrow> commonIngratitude a"
    "\<forall> a. specialIngratitude a \<longrightarrow> aimsAtContempt a"
  shows "commonIngratitude deed \<and> \<not> specialIngratitude deed"
  by (rule a_general_circumstance_of_ingratitude_need_not_be_a_separately_intended_contempt[where laterSin=deed and afterBenefit=afterBenefit and specificallyIntendsContempt=aimsAtContempt and generalIngratitude=commonIngratitude and distinctIngratitude=specialIngratitude, OF assms(1-4)])

lemma the_principal_aim_can_differ_from_the_exterior_fault_and_disregard_for_a_precept_can_accompany_an_act_without_being_its_motive:
  fixes deed :: "'a"
    and outward intended :: "'f"
    and byObject byPurpose principal :: "'a \<Rightarrow> 'f"
    and sinful disregards aimsAtContempt :: "'a \<Rightarrow> bool"
  assumes "byObject deed = outward"
    "byPurpose deed = intended"
    "\<forall> a. principal a = byPurpose a"
    "outward \<noteq> intended"
    "sinful deed \<and> \<not> aimsAtContempt deed"
    "\<forall> a. sinful a \<longrightarrow> disregards a"
  shows "(principal deed = intended \<and> byObject deed \<noteq> principal deed) \<and> (disregards deed \<and> \<not> (\<forall> a. sinful a \<longrightarrow> aimsAtContempt a))"
proof -
  have h: "principal deed = intended \<and> byObject deed \<noteq> principal deed" by (rule the_outward_fault_remains_when_the_agent_is_named_principally_from_another_aim[where deed=deed and outwardFault=outward and intendedFault=intended and byObject=byObject and byPurpose=byPurpose and principal=principal, OF assms(1-4)])
  from h assms(5,6) show ?thesis by blast
qed

lemma the_positive_case_of_contempt_and_a_counterexample_to_its_universality_can_both_hold:
  fixes deliberate other :: "'a"
    and aims common specific :: "'a \<Rightarrow> bool"
  assumes "aims deliberate \<and> common other \<and> \<not> aims other"
    "\<forall> a. specific a \<longleftrightarrow> aims a"
  shows "(\<exists> a. specific a) \<and> (\<exists> a. common a \<and> \<not> specific a)"
  using assms by blast

end
