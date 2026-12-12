theory Aquinas_AppendixPurificationRemission
  imports Aquinas_AppendixPurificationMeasure
begin

lemma an_unrestricted_reading_of_the_gloss_would_exclude_later_forgiveness_of_any_uncorrected_fault:
  fixes venial :: "'e"
    and correctedBefore remittedAfter :: "'e \<Rightarrow> bool"
  assumes "\<not> correctedBefore venial"
      "(\<forall> x. remittedAfter x \<longrightarrow> correctedBefore x)"
  shows "\<not> remittedAfter venial"
  using assms by blast

lemma the_objection_treats_capacity_for_new_fault_and_for_release_from_an_old_fault_as_reciprocal:
  fixes soul :: "'e"
    and canCommitVenial canBeReleased :: "'e \<Rightarrow> bool"
  assumes "\<not> canCommitVenial soul"
      "(\<forall> x. canBeReleased x \<longrightarrow> canCommitVenial x)"
  shows "\<not> canBeReleased soul"
  using assms by blast

lemma a_strict_identity_of_all_moral_properties_would_preserve_a_venial_fault_until_judgment:
  fixes death judgmentDay :: "'e"
    and retainsVenial :: "'e \<Rightarrow> bool"
  assumes "retainsVenial death"
      "(\<forall> p. p death \<longleftrightarrow> p judgmentDay)"
  shows "retainsVenial judgmentDay"
  using assms by blast

lemma absence_of_all_merit_would_exclude_contrition_that_remits_actual_fault:
  fixes soul :: "'e"
    and canMerit canBeContrite canReceiveRemission :: "'e \<Rightarrow> bool"
  assumes "\<not> canMerit soul"
      "(\<forall> x. canBeContrite x \<longrightarrow> canMerit x)"
      "(\<forall> x. canReceiveRemission x \<longrightarrow> canBeContrite x)"
  shows "\<not> canReceiveRemission soul"
  using assms by blast

lemma the_objection_infers_absence_of_guilt_from_absence_of_its_originating_inclination:
  fixes separated :: "'e"
    and carnalInclination venialGuilt :: "'e \<Rightarrow> bool"
  assumes "\<not> carnalInclination separated"
      "(\<forall> x. venialGuilt x \<longrightarrow> carnalInclination x)"
  shows "\<not> venialGuilt separated"
  using assms by blast

lemma a_restriction_to_light_faults_cannot_be_explained_by_a_penal_effect_also_found_for_grave_faults:
  fixes grave :: "'e"
    and penalDebtCleared lightFault :: "'e \<Rightarrow> bool"
  assumes "penalDebtCleared grave"
      "\<not> lightFault grave"
  shows "\<not> ((\<forall> x. penalDebtCleared x \<longrightarrow> lightFault x))"
  using assms by blast

lemma the_application_of_pauls_combustible_materials_depends_on_an_interpretive_rule:
  fixes stubble :: "'e"
    and fault :: "'f"
    and figures :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and consumed :: "'e \<Rightarrow> bool"
    and remitted :: "'f \<Rightarrow> bool"
  assumes "figures stubble fault"
      "consumed stubble"
      "(\<forall> x y. figures x y \<longrightarrow> consumed x \<longrightarrow> remitted y)"
  shows "remitted fault"
  using assms by blast

lemma a_gloss_restricted_to_mortal_sin_and_a_merit_earned_earlier_leave_two_distinct_answers:
  fixes fault :: "'e"
    and venial mortal meritBefore correctedByLaterPenalty :: "'e \<Rightarrow> bool"
  assumes "venial fault"
      "(\<forall> x. venial x \<longrightarrow> \<not> mortal x)"
      "meritBefore fault"
      "(\<forall> x. meritBefore x \<longrightarrow> correctedByLaterPenalty x)"
  shows "\<not> mortal fault \<and> correctedByLaterPenalty fault"
  using assms by blast

lemma distinct_causes_support_remission_without_the_capacity_for_a_new_venial_fault:
  fixes soul :: "'e"
    and hasFomes gracedWill canCommitVenial canReceiveRemission :: "'e \<Rightarrow> bool"
  assumes "\<not> hasFomes soul"
      "gracedWill soul"
      "(\<forall> x. canCommitVenial x \<longrightarrow> hasFomes x)"
      "(\<forall> x. gracedWill x \<longrightarrow> canReceiveRemission x)"
  shows "\<not> canCommitVenial soul \<and> canReceiveRemission soul"
  using assms by blast

lemma stability_of_charity_does_not_entail_immutability_of_every_venial_fault:
  fixes before after :: "'e"
    and charityDegree :: "'e \<Rightarrow> nat"
    and guiltyOfVenial :: "'e \<Rightarrow> bool"
  assumes "charityDegree before = charityDegree after"
      "guiltyOfVenial before"
      "\<not> guiltyOfVenial after"
  shows "\<not> ((\<forall> x y. charityDegree x = charityDegree y \<longrightarrow> (guiltyOfVenial x \<longleftrightarrow> guiltyOfVenial y)))"
  using assms by blast

lemma the_exclusion_of_merit_for_essential_reward_leaves_room_for_an_accidental_effect:
  fixes soul :: "'e"
    and meritsEssential meritsAccidental gainsRemission :: "'e \<Rightarrow> bool"
  assumes "\<not> meritsEssential soul"
      "meritsAccidental soul"
      "(\<forall> x. meritsAccidental x \<longrightarrow> gainsRemission x)"
  shows "\<not> meritsEssential soul \<and> gainsRemission soul"
  using assms by blast

lemma cessation_of_an_originating_disposition_need_not_remove_its_acquired_effect:
  fixes later :: "'e"
    and bodilyInclination mentalFault :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilyInclination later"
      "mentalFault later"
  shows "\<not> ((\<forall> t. \<not> bodilyInclination t \<longrightarrow> \<not> mentalFault t))"
  using assms by blast

end
