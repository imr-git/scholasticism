theory Aquinas_PermissionOfFaultAndTheGroundOfPenalty
  imports Aquinas_ThePlanAndTheTimeOfItsExecution
begin

lemma wisdoms_universal_love_excludes_reprobation_if_love_excludes_withholding_any_good:
  fixes human existing loved reprobated :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> existing x"
    "\<forall> x. existing x \<longrightarrow> loved x"
    "\<forall> x. loved x \<longrightarrow> \<not> reprobated x"
  shows "\<forall> x. human x \<longrightarrow> loved x \<and> \<not> reprobated x"
  using assms by auto

lemma the_inference_from_reprobation_to_causing_fault_requires_a_symmetry_rejected_by_the_reading_of_hosea:
  fixes person :: "'kind"
    and reprobated faultFromGod faultFromSelf :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. reprobated x \<longrightarrow> faultFromGod x"
    "faultFromSelf person"
    "\<forall> x. faultFromSelf x \<longrightarrow> \<not> faultFromGod x"
  shows "\<not> reprobated person"
  using assms by auto

lemma the_imputability_objection_needs_unconditional_inability_to_avoid_the_act_for_which_blame_is_given:
  fixes reprobated avoidLoss avoidFault blamed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. reprobated x \<longrightarrow> \<not> avoidLoss x"
    "\<forall> x. avoidFault x \<longrightarrow> avoidLoss x"
    "\<forall> x. blamed x \<longrightarrow> avoidFault x"
  shows "\<forall> x. reprobated x \<longrightarrow> \<not> blamed x"
  using assms by auto

lemma the_contrast_of_jacob_and_esau_gives_a_counterexample_to_uniform_favor_at_the_level_under_discussion:
  fixes jacob esau :: "'person"
    and good :: "'kind"
    and favored :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "favored jacob good"
    "\<not> favored esau good"
  shows "jacob \<noteq> esau \<and> \<not> (\<forall> x y g. favored x g \<longrightarrow> favored y g)"
  proof -
  have d: "jacob \<noteq> esau" using assms by auto
  have n: "\<not> (\<forall> x y g. favored x g \<longrightarrow> favored y g)" using assms by blast
  show ?thesis using d n by blast
qed

lemma the_conjunction_of_permitted_fault_and_just_penalty_does_not_identify_permission_with_production_of_fault:
  fixes falls culpable permits penalizes producesFault :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. falls x \<longrightarrow> permits x"
    "\<forall> x. culpable x \<longrightarrow> penalizes x"
    "\<exists> x. falls x \<and> culpable x"
    "\<forall> x. culpable x \<longrightarrow> \<not> producesFault x"
  shows "\<exists> x. permits x \<and> penalizes x \<and> \<not> producesFault x"
  using permission_of_fault_and_penalty_for_fault[where fallsShort=falls and culpable=culpable and permitted=permits and punishable=penalizes, OF assms(1-3)] assms(4) by blast

lemma withholding_one_good_from_a_recipient_is_consistent_with_willing_a_different_good_to_that_recipient:
  fixes person :: "'person"
    and good glory :: "'kind"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wills person good"
    "\<not> wills person glory"
  shows "good \<noteq> glory \<and> (\<exists> g. wills person g) \<and> \<not> (\<forall> g. wills person g)"
  using assms by auto

lemma a_fault_from_free_choice_can_ground_a_later_penalty_while_the_hardening_reading_assigns_no_impulse_to_sin:
  fixes person :: "'kind"
    and withheld hardened impelled culpable penalized :: "'kind \<Rightarrow> bool"
  assumes "withheld person"
    "\<forall> x. withheld x \<longrightarrow> hardened x"
    "\<not> impelled person"
    "culpable person"
    "\<forall> x. culpable x \<longrightarrow> penalized x"
  shows "(hardened person \<and> penalized person) \<and> \<not> (\<forall> x. hardened x \<longrightarrow> impelled x)"
  using foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy[where person=person and withheld=withheld and hardened=hardened and impelled=impelled and culpable=culpable, OF assms(1-4)] assms(5) by blast

lemma a_fixed_failure_to_attain_the_end_does_not_fix_which_particular_fault_occurs:
  fixes actual alternative :: "'kind"
    and underDecree attains thisFault :: "'kind \<Rightarrow> bool"
  assumes "underDecree actual \<and> underDecree alternative"
    "\<forall> w. underDecree w \<longrightarrow> \<not> attains w"
    "thisFault actual"
    "\<not> thisFault alternative"
  shows "(\<not> attains actual \<and> \<not> attains alternative) \<and> \<not> (\<forall> w. underDecree w \<longrightarrow> thisFault w) \<and> actual \<noteq> alternative"
  proof -
  have d: "actual \<noteq> alternative" using assms(3,4) by auto
  show ?thesis using assms d by blast
qed

end
