theory The_Desert_Of_Honor_Office_And_The_End_Of_Recognition_Disputed
  imports Present_Capacity_Assistance_And_The_Measure_Of_Presumption_Disputed
begin

lemma the_goodness_of_honor_as_an_external_good_does_not_determine_every_act_of_desiring_it:
  fixes seeks :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and good :: "'g \<Rightarrow> bool"
    and commendable :: "'a \<Rightarrow> bool"
    and desire :: "'a"
    and honor :: "'g"
  assumes "good honor"
    "seeks desire honor"
    "\<forall> a g. seeks a g \<longrightarrow> good g \<longrightarrow> commendable a"
  shows "commendable desire"
  using assms by blast

lemma a_reward_due_from_others_cannot_settle_the_recipients_further_intention_in_desiring_it:
  fixes fittingDesert seeksAsFinalEnd dulyOrdered :: "'a \<Rightarrow> bool"
    and honor :: "'a"
  assumes "fittingDesert honor"
    "seeksAsFinalEnd honor"
    "\<forall> a. dulyOrdered a \<longrightarrow> \<not> seeksAsFinalEnd a"
  shows "\<exists> a. fittingDesert a \<and> \<not> dulyOrdered a"
  by (rule a_deserved_honor_can_still_be_desired_under_an_improper_end[where honor=honor and seeksAsFinalEnd=seeksAsFinalEnd]) (use assms in auto)+

lemma the_good_effect_of_an_incentive_to_some_people_does_not_alone_settle_the_moral_order_of_every_appetite_for_honor:
  fixes promptsGood fittingDesire :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "promptsGood desire"
    "\<forall> a. promptsGood a \<longrightarrow> fittingDesire a"
  shows "fittingDesire desire"
  using assms by blast

lemma first_corinthians_identifies_a_disorder_of_self_seeking_opposed_to_charity:
  fixes inordinateSelfSeeking opposesCharity sinful :: "'a \<Rightarrow> bool"
    and ambition :: "'a"
  assumes "inordinateSelfSeeking ambition"
    "\<forall> a. inordinateSelfSeeking a \<longrightarrow> opposesCharity a"
    "\<forall> a. opposesCharity a \<longrightarrow> sinful a"
  shows "sinful ambition"
  using assms by blast

definition ordered_desire_for_honor :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "ordered_desire_for_honor deserved referred_to_God for_neighbors = (deserved \<and> referred_to_God \<and> for_neighbors)"
lemma a_fitting_desire_for_recognition_requires_desert_reference_to_god_and_reference_to_others_good:
  "\<not> ordered_desire_for_honor False True True \<and> \<not> ordered_desire_for_honor True False True \<and>
   \<not> ordered_desire_for_honor True True False \<and> ordered_desire_for_honor True True True"
  by (simp add: ordered_desire_for_honor_def)

lemma the_honor_others_can_offer_as_testimony_to_virtue_need_not_exhaust_the_good_the_virtuous_person_seeks:
  fixes manifestsVirtue fullyRepaysVirtue :: "'a \<Rightarrow> bool"
    and honor :: "'a"
  assumes "manifestsVirtue honor"
    "\<not> fullyRepaysVirtue honor"
  shows "\<not> (\<forall> a. manifestsVirtue a \<longrightarrow> fullyRepaysVirtue a)"
  by (rule a_great_human_honor_can_manifest_virtue_without_being_an_adequate_repayment_for_it[where greatHonor=honor]) (use assms in auto)+

lemma acting_solely_for_honor_can_produce_an_appearance_of_virtue_without_its_due_choice:
  fixes appearsCourageous choosesDueEnd fromVirtue :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "appearsCourageous deed"
    "\<not> choosesDueEnd deed"
    "\<forall> a. fromVirtue a \<longrightarrow> choosesDueEnd a"
  shows "\<exists> a. appearsCourageous a \<and> \<not> fromVirtue a"
  by (rule the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue[where act=deed and choosesDueEnd=choosesDueEnd]) (use assms in auto)+

lemma an_argument_for_only_one_excess_presupposes_that_the_same_comparison_governs_both_the_deed_and_the_honor:
  fixes excess :: "'v \<Rightarrow> bool"
    and presumption ambition :: "'v"
  assumes "excess presumption"
    "ambition \<noteq> presumption"
    "\<forall> a b. excess a \<longrightarrow> excess b \<longrightarrow> a = b"
  shows "\<not> excess ambition"
  using assms by blast

lemma jasons_desire_for_office_does_not_exclude_desire_for_the_honor_attached_to_that_office:
  fixes seeksOffice seeksHonor :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "seeksOffice petition"
    "\<forall> a. seeksOffice a \<longrightarrow> \<not> seeksHonor a"
  shows "\<not> seeksHonor petition"
  using assms by blast

lemma external_pomp_in_acts_and_chronicles_excludes_honor_only_if_its_signs_and_its_purpose_are_unrelated:
  fixes outwardDisplay expressesHonor :: "'a \<Rightarrow> bool"
    and ceremony :: "'a"
  assumes "outwardDisplay ceremony"
    "\<forall> a. outwardDisplay a \<longrightarrow> \<not> expressesHonor a"
  shows "\<not> expressesHonor ceremony"
  using assms by blast

lemma the_desire_for_sole_preeminence_fails_magnanimitys_measure_when_the_honor_it_seeks_is_disordered:
  fixes ambitious measuredInHonor magnanimous :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "ambitious desire"
    "\<forall> a. ambitious a \<longrightarrow> \<not> measuredInHonor a"
    "\<forall> a. magnanimous a \<longrightarrow> measuredInHonor a"
  shows "\<not> magnanimous desire"
  by (rule an_inordinate_desire_for_honor_excludes_magnanimitys_due_use[where ambitious=ambitious and measuredInHonor=measuredInHonor]) (use assms in auto)+

lemma an_undertaking_can_fit_capacity_while_the_honor_claim_still_exceeds_desert:
  fixes work capacity claim desert :: "nat"
  assumes "work \<le> capacity"
    "desert < claim"
  shows "\<not> capacity < work \<and> \<not> claim \<le> desert"
  using assms by arith

lemma office_can_be_sought_for_its_honors_or_for_work_beyond_the_applicants_real_capacity:
  fixes seeksOffice seeksItsHonor exceedsCapacityOfOffice :: "'a \<Rightarrow> bool"
    and application :: "'a"
  assumes "seeksOffice application"
    "exceedsCapacityOfOffice application"
    "\<not> seeksItsHonor application"
  shows "exceedsCapacityOfOffice application \<and> \<not> (\<forall> a. seeksOffice a \<longrightarrow> seeksItsHonor a)"
  using assms by blast

lemma the_seat_of_distinction_in_james_can_make_the_ceremony_an_outward_sign_of_honor:
  fixes publicHonor mustBeManifested requiresOutwardSign :: "'a \<Rightarrow> bool"
    and seating :: "'a"
  assumes "publicHonor seating"
    "\<forall> a. publicHonor a \<longrightarrow> mustBeManifested a"
    "\<forall> a. mustBeManifested a \<longrightarrow> requiresOutwardSign a"
  shows "requiresOutwardSign seating"
  by (rule honor_intended_as_human_testimony_needs_an_outward_sign[where publicHonor=publicHonor and mustBeManifested=mustBeManifested]) (use assms in auto)+

end
