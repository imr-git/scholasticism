theory One_Intellectual_Faculty_And_Different_Modes_Of_Knowing
  imports Aquinas_AngelicKnowledge The_First_Disorder_And_The_Belief_In_Leniency
begin

lemma gregorys_common_predicate_of_understanding_entails_a_shared_capacity_for_lesser_fault_only_with_a_transfer_rule:
  fixes human angel :: "'p"
    and understands canErrLightly :: "'p \<Rightarrow> bool"
  assumes "understands human \<and> understands angel"
    "canErrLightly human"
    "\<forall> p q. understands p \<longrightarrow> understands q \<longrightarrow> canErrLightly p \<longrightarrow> canErrLightly q"
  shows "canErrLightly angel"
  using assms by blast

lemma a_human_and_an_angel_can_share_intellection_while_differing_on_the_need_to_acquire_a_conclusion_by_discourse:
  fixes result :: "'c"
    and follows seen later humanLater :: "'c \<Rightarrow> bool"
  assumes "follows result"
    "\<forall> c. follows c \<longrightarrow> seen c"
    "\<forall> c. seen c \<longrightarrow> \<not> later c"
    "humanLater result"
  shows "(seen result \<and> \<not> later result \<and> humanLater result) \<and> \<not> (\<forall> c. humanLater c \<longrightarrow> later c)"
proof -
 note n = principles_contain_conclusions_without_acquisition_by_discourse[where follows=follows and seenInPrinciple=seen and unknownUntilInference=later, OF assms(2,3)]
 from n assms(1,2,4) show ?thesis by blast
qed

lemma a_greater_power_to_prefer_a_created_good_gives_the_lesser_disordered_case_only_if_the_options_are_downward_closed:
  fixes inversion lesser :: "'k"
    and below :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and possible :: "'k \<Rightarrow> bool"
  assumes "possible inversion"
    "below lesser inversion"
    "\<forall> a b. possible b \<longrightarrow> below a b \<longrightarrow> possible a"
  shows "possible lesser"
  using assms by blast

lemma an_angelic_choice_of_a_lesser_good_in_its_order_to_an_end_either_refers_it_to_the_due_end_or_to_a_disordered_one:
  fixes choice :: "'a"
    and refersRight refersWrong isolated :: "'a \<Rightarrow> bool"
  assumes "refersRight choice \<or> refersWrong choice"
    "\<forall> a. isolated a \<longrightarrow> \<not> refersRight a \<and> \<not> refersWrong a"
  shows "\<not> isolated choice"
  using assms by blast

lemma a_light_outward_object_remains_light_for_every_agent_if_only_a_special_prohibition_can_change_its_imputation:
  fixes jest :: "'a"
    and lightObject speciallyForbidden lightChoice :: "'a \<Rightarrow> bool"
  assumes "lightObject jest"
    "\<not> speciallyForbidden jest"
    "\<forall> a. lightObject a \<longrightarrow> \<not> speciallyForbidden a \<longrightarrow> lightChoice a"
  shows "lightChoice jest"
  using assms by blast

lemma the_apparent_lightness_of_an_outward_jest_cannot_determine_its_gravity_when_the_end_intended_is_grave:
  fixes jest :: "'a"
    and lightObject graveEnd graveChoice :: "'a \<Rightarrow> bool"
  assumes "lightObject jest"
    "graveEnd jest"
    "\<forall> a. graveEnd a \<longrightarrow> graveChoice a"
  shows "(lightObject jest \<and> graveChoice jest) \<and> \<not> (\<forall> a. lightObject a \<longrightarrow> \<not> graveChoice a)"
  using assms by blast

lemma the_comparison_with_original_harmony_applies_only_on_the_assumption_that_the_angelic_order_is_at_least_as_firm:
  fixes human angel :: "'p"
    and lessFirm :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and canHaveIsolatedFault :: "'p \<Rightarrow> bool"
  assumes "lessFirm human angel"
    "\<not> canHaveIsolatedFault human"
    "\<forall> p q. lessFirm p q \<longrightarrow> canHaveIsolatedFault q \<longrightarrow> canHaveIsolatedFault p"
  shows "\<not> canHaveIsolatedFault angel"
  using assms by blast

lemma a_governing_end_excludes_an_isolated_lesser_disorder_in_angelic_choice_without_reclassifying_natural_appetite_as_choice:
  fixes choice naturalMotion :: "'a"
    and charitable averted light chosen natural :: "'a \<Rightarrow> bool"
  assumes "charitable choice \<or> averted choice"
    "\<forall> a. charitable a \<longrightarrow> \<not> light a"
    "\<forall> a. averted a \<longrightarrow> \<not> light a"
    "chosen choice"
    "natural naturalMotion \<and> \<not> chosen naturalMotion"
  shows "(chosen choice \<and> \<not> light choice) \<and> (natural naturalMotion \<and> \<not> chosen naturalMotion) \<and> choice \<noteq> naturalMotion"
proof -
 note n = the_fixed_angelic_end_precludes_a_merely_venial_choice[where fromCharity=charitable and fromAvertedEnd=averted and merelyVenial=light and choice=choice, OF assms(1-3)]
 from n assms(4,5) show ?thesis by metis
qed

end
