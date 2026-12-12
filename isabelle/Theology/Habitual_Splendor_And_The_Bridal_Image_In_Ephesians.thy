theory Habitual_Splendor_And_The_Bridal_Image_In_Ephesians
  imports Moral_Venial_Effects Addition_Subtraction_And_Deliberate_Choice
begin

lemma the_brides_difficult_approach_described_in_the_sermon_is_compatible_with_life_and_requires_a_further_premise_for_complete_separation:
  fixes bride :: "'p"
    and disfigured approaches dead excluded :: "'p \<Rightarrow> bool"
  assumes "disfigured bride"
    "approaches bride"
    "\<not> dead bride"
    "\<forall> p. excluded p \<longrightarrow> \<not> approaches p"
  shows "(disfigured bride \<and> \<not> dead bride \<and> \<not> excluded bride) \<and> \<not> (\<forall> p. disfigured p \<longrightarrow> excluded p)"
  using assms by blast

lemma a_preparatory_series_can_precede_complete_separation_when_an_additional_grave_choice_accounts_for_the_loss:
  fixes preparation graveChoice :: "'a"
    and retains separates :: "'a \<Rightarrow> bool"
    and disposes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "disposes preparation graveChoice"
    "retains preparation"
    "\<forall> a. retains a \<longrightarrow> \<not> separates a"
    "separates graveChoice"
  shows "(disposes preparation graveChoice \<and> \<not> separates preparation \<and> separates graveChoice) \<and> preparation \<noteq> graveChoice"
  using assms by metis

lemma a_rule_associating_stain_with_every_disordered_act_without_further_condition_applies_equally_to_a_lesser_fault:
  fixes lesser :: "'a"
    and disordered stained :: "'a \<Rightarrow> bool"
  assumes "disordered lesser"
    "\<forall> a. disordered a \<longrightarrow> stained a"
  shows "stained lesser"
  using assms by blast

lemma a_shared_disorder_in_the_act_is_consistent_with_different_effects_on_the_habit:
  fixes light grave :: "'a"
    and disordered retains :: "'a \<Rightarrow> bool"
  assumes "disordered light \<and> disordered grave"
    "retains light \<and> \<not> retains grave"
  shows "(disordered light \<and> retains light) \<and> (disordered grave \<and> \<not> retains grave) \<and> light \<noteq> grave"
  using assms by metis

lemma the_mere_affective_contact_with_a_temporal_thing_would_suffice_for_stain_if_every_such_contact_blocked_the_light:
  fixes act :: "'a"
    and contact blocks stain :: "'a \<Rightarrow> bool"
  assumes "contact act"
    "\<forall> a. contact a \<longrightarrow> blocks a"
    "\<forall> a. blocks a \<longrightarrow> stain a"
  shows "stain act"
  using assms by blast

lemma a_created_good_touched_as_a_means_leaves_missing_the_final_attachment_needed_for_total_exclusion_of_light:
  fixes act :: "'a"
    and contact finalAim totalBlock :: "'a \<Rightarrow> bool"
  assumes "contact act"
    "\<not> finalAim act"
    "\<forall> a. totalBlock a \<longrightarrow> finalAim a"
  shows "(contact act \<and> \<not> totalBlock act) \<and> \<not> (\<forall> a. contact a \<longrightarrow> totalBlock a)"
  using assms by blast

lemma the_gloss_on_ephesians_and_its_criminal_reading_of_stain_excludes_a_lesser_fault_from_the_proper_predicate_but_does_not_identify_every_defect_with_crime:
  fixes lesser :: "'a"
    and blemish criminal faulty :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. blemish a \<longrightarrow> criminal a"
    "\<not> criminal lesser"
    "faulty lesser"
  shows "(faulty lesser \<and> \<not> blemish lesser) \<and> \<not> (\<forall> a. faulty a \<longrightarrow> blemish a)"
  using assms by blast

lemma the_qualified_stain_of_an_impeded_exercise_can_coexist_with_the_absence_of_a_persistent_stain:
  fixes act :: "'a"
    and venial impedes retains proper limitedStain :: "'a \<Rightarrow> bool"
  assumes "venial act"
    "\<forall> a. venial a \<longrightarrow> impedes a \<and> retains a"
    "\<forall> a. proper a \<longrightarrow> \<not> retains a"
    "\<forall> a. impedes a \<longrightarrow> limitedStain a"
  shows "(limitedStain act \<and> retains act \<and> \<not> proper act) \<and> \<not> (\<forall> a. limitedStain a \<longrightarrow> proper a)"
proof -
 note h = venial_disorder_impedes_use_while_preserving_habitual_splendor[where venial=venial and impedesUse=impedes and preservesHabit=retains and properStain=proper and a=act, OF assms(1-3)]
 from h assms(1,2,4) show ?thesis by blast
qed

end
