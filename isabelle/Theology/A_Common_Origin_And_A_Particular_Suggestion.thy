theory A_Common_Origin_And_A_Particular_Suggestion
  imports Resisting_The_Proposal_And_The_Authority_Collected_By_Augustine
begin

lemma the_dionysian_claim_about_the_causation_of_evils_reaches_direct_individual_suggestions_only_if_its_causal_quantifier_is_read_in_that_sense:
  fixes fault arisesFromCommonOrigin individuallySuggested :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> arisesFromCommonOrigin a"
    "\<forall> a. arisesFromCommonOrigin a \<longrightarrow> individuallySuggested a"
  shows "\<forall> a. fault a \<longrightarrow> individuallySuggested a"
  using assms by blast

lemma a_cause_of_the_common_proneness_can_be_related_to_every_fault_through_that_origin_without_giving_each_fault_its_own_suggestion:
  fixes occasion :: "'a"
    and fault commonOrigin particularSuggestion :: "'a \<Rightarrow> bool"
  assumes "fault occasion \<and> \<not> particularSuggestion occasion"
    "\<forall> a. fault a \<longrightarrow> commonOrigin a"
  shows "(commonOrigin occasion \<and> \<not> particularSuggestion occasion) \<and> \<not> (\<forall> a. commonOrigin a \<longrightarrow> particularSuggestion a)"
  using assms by blast

lemma joining_john_on_servitude_to_sin_and_peter_on_conquest_establishes_a_direct_conquest_only_under_a_converse_rule_for_servitude:
  fixes wrong servant overcome suggested :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. wrong p \<longrightarrow> servant p"
    "\<forall> p. servant p \<longrightarrow> overcome p"
    "\<forall> p. overcome p \<longrightarrow> suggested p"
  shows "\<forall> p. wrong p \<longrightarrow> suggested p"
  using assms by blast

lemma one_can_become_a_servant_through_voluntary_submission_without_first_being_overcome_by_an_external_proposal:
  fixes person :: "'p"
    and selfSubmits isServant conquered :: "'p \<Rightarrow> bool"
  assumes "selfSubmits person \<and> \<not> conquered person"
    "\<forall> p. selfSubmits p \<longrightarrow> isServant p"
  shows "(isServant person \<and> \<not> conquered person) \<and> \<not> (\<forall> p. isServant p \<longrightarrow> conquered p)"
  using assms by blast

lemma gregorys_comparison_of_the_unaided_angelic_fall_with_human_fall_requires_an_extra_rule_to_make_every_unprompted_human_fault_irremediable:
  fixes human :: "'a"
    and prompted remediable :: "'a \<Rightarrow> bool"
  assumes "remediable human"
    "\<forall> a. \<not> prompted a \<longrightarrow> \<not> remediable a"
  shows "prompted human"
  using assms by blast

lemma absence_of_a_new_suggestion_and_absence_of_a_disposition_left_by_an_earlier_suggestion_are_two_distinct_conditions:
  fixes angel later :: "'a"
    and prompted inheritedProneness :: "'a \<Rightarrow> bool"
  assumes "\<not> prompted angel \<and> \<not> inheritedProneness angel"
    "\<not> prompted later \<and> inheritedProneness later"
  shows "(\<not> prompted angel \<and> \<not> prompted later \<and> angel \<noteq> later) \<and> \<not> (\<forall> a. \<not> prompted a \<longrightarrow> \<not> inheritedProneness a)"
  using assms by metis

lemma gennadiuss_case_of_a_wrong_thought_arising_from_ones_own_choice_excludes_universal_individual_demonic_instigation:
  fixes thought :: "'a"
    and bad personal suggested good divineAid :: "'a \<Rightarrow> bool"
  assumes "bad thought \<and> personal thought \<and> \<not> suggested thought"
    "\<forall> a. good a \<longrightarrow> divineAid a"
  shows "(\<exists> a. bad a \<and> personal a \<and> \<not> suggested a) \<and> (\<not> (\<forall> a. bad a \<longrightarrow> suggested a) \<and> (\<forall> a. good a \<longrightarrow> divineAid a))"
  using assms by blast

lemma an_appetite_for_food_that_can_be_governed_or_exceed_its_measure_explains_how_a_particular_fault_can_arise_without_a_new_suggestion:
  fixes measured excess :: "'a"
    and hunger followsRule disordered prompted :: "'a \<Rightarrow> bool"
  assumes "hunger measured \<and> hunger excess"
    "followsRule measured \<and> \<not> followsRule excess"
    "\<forall> a. disordered a \<longleftrightarrow> \<not> followsRule a"
    "\<not> prompted excess"
  shows "(hunger measured \<and> \<not> disordered measured) \<and> (hunger excess \<and> disordered excess \<and> \<not> prompted excess) \<and> \<not> (\<forall> a. disordered a \<longrightarrow> prompted a)"
proof -
 note r = a_natural_appetite_for_food_can_be_common_to_a_measured_act_and_a_choice_that_fails_to_observe_its_due_rule[where moderate=measured and immoderate=excess and hunger=hunger and followsRule=followsRule and disorder=disordered, OF assms(1-3)]
 from r assms(4) show ?thesis by blast
qed

end
