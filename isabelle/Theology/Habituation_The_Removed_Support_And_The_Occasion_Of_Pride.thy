theory Habituation_The_Removed_Support_And_The_Occasion_Of_Pride
  imports Pardon_Mitigation_And_The_Kind_Of_The_Chosen_Object
begin

lemma the_exclusion_of_a_disposition_from_an_opposed_kind_depends_on_the_sense_of_opposition_being_assumed:
  fixes light grave :: "'k"
    and opposed disposes :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "opposed light grave"
    "\<forall> x y. opposed x y \<longrightarrow> \<not> disposes x y"
  shows "\<not> disposes light grave"
  using assms by blast

lemma an_accidental_disposition_and_a_substantial_form_supply_an_instance_of_distinct_modes_with_a_real_order_of_preparation:
  fixes quality form :: "'d"
    and accidental substantial :: "'d \<Rightarrow> bool"
    and prepares :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "accidental quality \<and> substantial form"
    "\<forall> d. substantial d \<longrightarrow> \<not> accidental d"
    "prepares quality form"
  shows "(quality \<noteq> form \<and> prepares quality form) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> \<not> prepares x y)"
  using assms by metis

lemma a_species_preserving_rule_for_direct_habituation_excludes_producing_a_different_species_under_that_rule:
  fixes first later :: "'k"
    and direct :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "first \<noteq> later"
    "\<forall> x y. direct x y \<longrightarrow> x = y"
  shows "\<not> direct first later"
  using assms by blast

lemma acts_with_distinct_specific_objects_can_share_the_wider_defect_of_disregarding_due_order:
  fixes lesser greater :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and disregards :: "'a \<Rightarrow> bool"
  assumes "kind lesser \<noteq> kind greater"
    "disregards lesser \<and> disregards greater"
  shows "(disregards lesser \<and> disregards greater) \<and> \<not> (\<forall> a b. disregards a \<longrightarrow> disregards b \<longrightarrow> kind a = kind b)"
  using assms by blast

lemma counting_every_occasion_of_pride_as_a_venial_fault_would_classify_a_good_gift_to_the_community_as_a_fault:
  fixes gift :: "'a"
    and good occasion faulty :: "'a \<Rightarrow> bool"
  assumes "good gift"
    "occasion gift"
    "\<forall> a. occasion a \<longrightarrow> faulty a"
  shows "good gift \<and> faulty gift"
  using assms by blast

lemma the_gift_about_which_a_person_boasts_can_be_good_without_having_an_inherent_tendency_to_boasting:
  fixes gift :: "'a"
    and good occasion inherentlyPrepares :: "'a \<Rightarrow> bool"
  assumes "good gift"
    "occasion gift"
    "\<forall> a. good a \<longrightarrow> \<not> inherentlyPrepares a"
  shows "(occasion gift \<and> \<not> inherentlyPrepares gift) \<and> \<not> (\<forall> a. occasion a \<longrightarrow> inherentlyPrepares a)"
  using assms by blast

lemma sirachs_warning_about_disregarding_little_things_identifies_a_gradual_decline_without_saying_the_grave_act_already_exists:
  fixes agent :: "'p"
    and despises declines disposed :: "'p \<Rightarrow> bool"
  assumes "despises agent"
    "\<forall> p. despises p \<longrightarrow> declines p"
    "\<forall> p. declines p \<longrightarrow> disposed p"
  shows "declines agent \<and> disposed agent"
  using assms by blast

lemma a_habit_can_point_to_its_own_operation_as_an_end_and_can_also_weaken_a_distinct_restraint:
  fixes agent :: "'p"
    and accustomed weakens indirectly strength maySetAsEnd :: "'p \<Rightarrow> bool"
  assumes "accustomed agent"
    "\<forall> p. accustomed p \<longrightarrow> weakens p"
    "\<forall> p. weakens p \<longrightarrow> indirectly p"
    "\<forall> p. accustomed p \<longrightarrow> strength p"
    "\<forall> p. strength p \<longrightarrow> maySetAsEnd p"
  shows "(strength agent \<and> maySetAsEnd agent) \<and> (weakens agent \<and> indirectly agent)"
proof -
 note h = habitual_small_disorders_can_remove_a_restraint[where accustomedToOmit=accustomed and weakensRestraint=weakens and disposedToGrave=indirectly and a=agent, OF assms(1-3)]
 from h assms(1,2,4,5) show ?thesis by blast
qed

end
