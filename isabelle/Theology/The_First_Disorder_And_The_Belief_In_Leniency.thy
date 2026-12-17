theory The_First_Disorder_And_The_Belief_In_Leniency
  imports Lombard_Pride_And_Initial_Knowledge_Arguments The_Foundation_And_The_Three_Combustible_Materials
begin

lemma the_inference_from_adams_belief_to_the_real_possibility_of_a_first_lighter_fault_needs_reliability_about_the_object_of_that_belief:
  fixes claim :: "'c"
    and believes possible :: "'c \<Rightarrow> bool"
  assumes "believes claim"
    "\<forall> x. believes x \<longrightarrow> possible x"
  shows "possible claim"
  using assms by blast

lemma adams_expectation_of_leniency_does_not_identify_his_offense_as_a_venial_act_by_object:
  fixes adam eve :: "'p"
    and equality leniency :: "'c"
    and believes :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and lightByObject :: "'c \<Rightarrow> bool"
  assumes "believes eve equality"
    "\<not> believes adam equality"
    "believes adam leniency"
    "\<not> lightByObject leniency"
  shows "(equality \<noteq> leniency \<and> \<not> (\<forall> c. believes eve c \<longrightarrow> believes adam c)) \<and> (believes adam leniency \<and> \<not> lightByObject leniency)"
proof -
 note d = belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors[where adam=adam and eve=eve and equality=equality and leniency=leniency and believes=believes, OF assms(1-3)]
 from d assms(3,4) show ?thesis by blast
qed

lemma an_inward_fault_before_the_visible_deed_counts_as_an_earlier_venial_fault_only_if_the_visible_deed_is_the_first_grave_one:
  fixes pride deed :: "'a"
    and before :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faulty grave light :: "'a \<Rightarrow> bool"
  assumes "faulty pride \<and> before pride deed"
    "\<forall> a. before a deed \<longrightarrow> \<not> grave a"
    "\<forall> a. faulty a \<longrightarrow> \<not> grave a \<longrightarrow> light a"
  shows "light pride \<and> before pride deed"
  using assms by blast

lemma the_intervening_proud_response_can_be_the_first_grave_fault_and_still_precede_the_outward_deed:
  fixes suggestion pride eating :: "nat"
    and firstGrave :: "nat \<Rightarrow> bool"
  assumes "suggestion < pride"
    "pride < eating"
    "firstGrave pride"
  shows "(suggestion < eating \<and> \<not> pride < suggestion) \<and> (firstGrave pride \<and> pride < eating)"
proof -
 note h = pride_can_precede_the_outward_act_without_preceding_the_suggestion[where suggestion=suggestion and pride=pride and deed=eating, OF assms(1,2)]
 from h assms(2,3) show ?thesis by blast
qed

lemma possibility_of_a_more_opposed_change_implies_possibility_of_a_less_opposed_one_only_under_a_downward_closure_rule:
  fixes grave light :: "'k"
    and lower :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and possible :: "'k \<Rightarrow> bool"
  assumes "lower light grave"
    "possible grave"
    "\<forall> x y. lower x y \<longrightarrow> possible y \<longrightarrow> possible x"
  shows "possible light"
  using assms by blast

lemma a_change_that_destroys_original_harmony_can_be_possible_when_a_disorder_that_would_preserve_it_is_excluded:
  fixes grave light :: "'a"
    and possible preserves disordered :: "'a \<Rightarrow> bool"
  assumes "possible grave \<and> \<not> preserves grave"
    "preserves light \<and> disordered light"
    "\<forall> a. preserves a \<longrightarrow> disordered a \<longrightarrow> \<not> possible a"
  shows "(possible grave \<and> \<not> possible light) \<and> \<not> (\<forall> a. disordered a \<longrightarrow> possible a)"
  using assms by blast

lemma a_fault_which_would_leave_innocence_intact_cannot_introduce_a_penal_debt_into_that_intact_state:
  fixes act :: "'a"
    and fault penalty intact :: "'a \<Rightarrow> bool"
  assumes "intact act"
    "\<forall> a. intact a \<longrightarrow> \<not> penalty a"
    "\<forall> a. fault a \<longrightarrow> penalty a"
  shows "\<not> fault act"
  using assms by blast

lemma original_subjection_of_lower_powers_excludes_a_first_isolated_lower_disorder_without_reclassifying_every_lesser_act_as_grave:
  fixes innocent :: "'p"
    and upper lower isolated :: "'p \<Rightarrow> bool"
    and dignityChangesObject :: "bool"
  assumes "\<forall> p. upper p \<longrightarrow> lower p"
    "\<forall> p. isolated p \<longrightarrow> \<not> lower p"
    "upper innocent"
    "\<not> dignityChangesObject"
  shows "(lower innocent \<and> \<not> isolated innocent) \<and> \<not> dignityChangesObject"
proof -
 note n = the_first_disorder_in_innocence_cannot_begin_below_the_highest_power[where highestSubject=upper and lowerOrdered=lower and venialAlone=isolated and a=innocent, OF assms(1-3)]
 from n assms(1,3,4) show ?thesis by blast
qed

end
