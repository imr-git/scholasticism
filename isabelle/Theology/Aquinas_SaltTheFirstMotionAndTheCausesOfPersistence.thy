theory Aquinas_SaltTheFirstMotionAndTheCausesOfPersistence
  imports Aquinas_TheStandingHouseTheHeatedWaterAndTheIlluminatedAir
begin

lemma identity_of_the_divine_act_does_not_force_every_created_relation_to_be_identical_at_creation_and_during_preservation:
  fixes creation preservation :: "'phase"
    and divineAct :: "'phase \<Rightarrow> 'act"
    and secondary :: "'phase \<Rightarrow> bool"
  assumes "divineAct creation = divineAct preservation"
    "\<not> secondary creation"
    "secondary preservation"
  shows "(divineAct creation = divineAct preservation \<and> creation \<noteq> preservation) \<and> \<not> (\<forall> x y. divineAct x = divineAct y \<longrightarrow> (secondary x \<longleftrightarrow> secondary y))"
  using assms by metis

lemma the_impossibility_of_a_creature_being_its_own_preserver_does_not_remove_every_case_of_preserving_another:
  fixes agent beneficiary :: "'being"
    and preserves :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "preserves agent beneficiary"
    "\<forall> a. \<not> preserves a a"
  shows "agent \<noteq> beneficiary \<and> \<not> (\<forall> a b. \<not> preserves a b)"
  using assms by metis

lemma a_cause_acting_on_a_subject_in_motion_can_remain_relevant_to_its_received_form_after_the_process_of_acquisition_ends:
  fixes onset later :: "'stage"
    and newAcquisition lit illuminatedByLamp :: "'stage \<Rightarrow> bool"
  assumes "newAcquisition onset \<and> lit onset"
    "\<not> newAcquisition later \<and> lit later"
    "\<forall> t. lit t \<longrightarrow> illuminatedByLamp t"
  shows "onset \<noteq> later \<and> (illuminatedByLamp later \<and> \<not> newAcquisition later)"
  using assms by metis

lemma an_intermediate_cause_on_which_an_effect_depends_in_being_meets_the_same_dependence_criterion_for_preservation:
  fixes principal minister :: "'agent"
    and beneficiary :: "'effect"
    and givesBeing conserves :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "givesBeing principal beneficiary"
    "givesBeing minister beneficiary"
    "minister \<noteq> principal"
    "\<forall> a e. givesBeing a e \<longrightarrow> conserves a e"
  shows "(conserves principal beneficiary \<and> conserves minister beneficiary) \<and> (\<exists> c. c \<noteq> principal \<and> conserves c beneficiary)"
  using assms by blast

lemma salt_counts_as_an_indirect_preserver_of_the_meat_when_blocking_rot_is_what_prevents_its_loss:
  fixes untreated salted :: "'case"
    and activeThreat spoiled survives :: "'case \<Rightarrow> bool"
  assumes "activeThreat untreated"
    "\<not> activeThreat salted"
    "\<forall> c. spoiled c \<longleftrightarrow> activeThreat c"
    "\<forall> c. \<not> spoiled c \<longrightarrow> survives c"
  shows "(spoiled untreated \<and> \<not> spoiled salted \<and> survives salted) \<and> untreated \<noteq> salted"
  using assms by metis

lemma an_ordered_chain_can_make_the_first_and_intermediate_causes_preservers_of_the_same_effect_in_different_positions:
  fixes first upper near effect :: "'being"
    and conserves sustains :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "conserves near effect"
    "sustains first upper \<and> sustains upper near"
    "\<forall> x y z. sustains x y \<longrightarrow> conserves y z \<longrightarrow> conserves x z"
  shows "conserves first effect \<and> conserves upper effect \<and> conserves near effect"
  using secondary_preservation_presupposes_the_first_preserving_cause[where first=upper and secondary=near and effect=effect and conserves=conserves and sustaining=sustains] secondary_preservation_presupposes_the_first_preserving_cause[where first=first and secondary=upper and effect=effect and conserves=conserves and sustaining=sustains] assms by blast

lemma the_continuity_of_a_series_and_the_difference_of_its_successive_members_call_for_distinct_explanatory_roles_in_the_celestial_example:
  fixes summer winter :: "'stage"
    and primaryActive :: "'stage \<Rightarrow> bool"
    and result :: "'stage \<Rightarrow> 'outcome"
  assumes "primaryActive summer = primaryActive winter"
    "result summer \<noteq> result winter"
  shows "\<not> (\<exists> f. \<forall> t. result t = f (primaryActive t))"
  proof
  assume "\<exists>f. \<forall>t. result t = f (primaryActive t)"
  then obtain f where eq: "\<forall>t. result t = f (primaryActive t)" by blast
  have a: "result summer = f (primaryActive summer)" by (rule spec[OF eq])
  have b: "result winter = f (primaryActive winter)" by (rule spec[OF eq])
  from a b assms show False by simp
qed

lemma immediate_creation_of_the_minister_and_its_beneficiary_is_compatible_with_the_beneficiarys_secondary_dependence:
  fixes first minister beneficiary :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and conserves sustains :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "created minister \<and> created beneficiary"
    "conserves minister beneficiary"
    "sustains first minister"
    "\<forall> x y z. sustains x y \<longrightarrow> conserves y z \<longrightarrow> conserves x z"
  shows "(created minister \<and> created beneficiary) \<and> (conserves first beneficiary \<and> conserves minister beneficiary)"
  using secondary_preservation_presupposes_the_first_preserving_cause[where first=first and secondary=minister and effect=beneficiary and conserves=conserves and sustaining=sustains, OF assms(2,3,4)] assms(1) by blast

lemma cajetans_first_ox_and_a_later_ox_distinguish_institution_of_the_causal_order_from_the_work_of_its_later_parents:
  fixes firstOx laterOx :: "'animal"
    and hasAnimalParent createdByGod dependsOnOrder :: "'animal \<Rightarrow> bool"
  assumes "\<not> hasAnimalParent firstOx \<and> createdByGod firstOx"
    "hasAnimalParent laterOx"
    "\<forall> x. createdByGod x \<longrightarrow> dependsOnOrder x"
  shows "(\<not> hasAnimalParent firstOx \<and> dependsOnOrder firstOx) \<and> firstOx \<noteq> laterOx \<and> \<not> (\<forall> x. dependsOnOrder x \<longrightarrow> hasAnimalParent x)"
  using assms by metis

lemma a_received_power_to_preserve_another_need_never_be_a_power_to_preserve_oneself:
  fixes agent other :: "'being"
    and given preserves :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "given agent other"
    "\<forall> x y. given x y \<longrightarrow> preserves x y"
    "\<forall> x. \<not> preserves x x"
  shows "preserves agent other \<and> \<not> preserves agent agent \<and> agent \<noteq> other"
  using assms by metis

lemma the_new_illumination_requires_a_change_in_the_air_while_the_continuation_of_its_light_requires_no_second_change:
  fixes dark onset later :: "'stage"
    and lit sourcePresent :: "'stage \<Rightarrow> bool"
  assumes "\<not> lit dark"
    "lit onset \<and> lit later"
    "\<forall> t. lit t \<longrightarrow> sourcePresent t"
  shows "(\<not> (lit dark \<longleftrightarrow> lit onset) \<and> (lit onset \<longleftrightarrow> lit later)) \<and> sourcePresent later"
  using assms by blast

end
