theory Voluntariness_Of_Particular_Choices_And_The_Distinction_From_Public_Reproach_Disputed
  imports Daniels_Abstention_The_Needs_Of_Embodied_Reason_And_The_Analogy_Of_Appetite_Disputed
begin

lemma the_higher_place_of_fortitude_yields_a_graver_opposed_vice_only_if_the_order_of_virtues_transfers_to_their_opposites:
  fixes superiorVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and graverVice :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and opposite :: "'v \<Rightarrow> 'b"
    and fortitude temperance :: "'v"
  assumes "superiorVirtue fortitude temperance"
    "\<forall> x y. superiorVirtue x y \<longrightarrow> graverVice (opposite x) (opposite y)"
  shows "graverVice (opposite fortitude) (opposite temperance)"
  using assms by blast

lemma aristotles_concession_for_overwhelming_pressure_blocks_an_inference_from_the_mere_fact_of_yielding:
  fixes yields weakPressure soft :: "'a \<Rightarrow> bool"
    and unusuallyStrong :: "'a"
  assumes "yields unusuallyStrong"
    "\<not> weakPressure unusuallyStrong"
    "\<forall> a. soft a \<longrightarrow> weakPressure a"
  shows "\<not> (\<forall> a. yields a \<longrightarrow> soft a)"
  by (rule yielding_under_overwhelming_pressure_does_not_establish_excessive_softness[where caseOfDuress=unusuallyStrong and defectOfSoftness=soft and weakPressure=weakPressure and yields=yields]) (use assms in auto)+

lemma wanting_safety_and_rejecting_a_vicious_identity_order_only_the_desire_for_the_general_end:
  fixes seeksSurvival rejectsCharacter choosesPleasure :: "'p \<Rightarrow> bool"
    and chooser :: "'p"
  assumes "seeksSurvival chooser"
    "rejectsCharacter chooser"
    "choosesPleasure chooser"
  shows "seeksSurvival chooser \<and> \<not> (\<forall> p. rejectsCharacter p \<longrightarrow> \<not> choosesPleasure p)"
  using assms by blast

lemma the_choice_of_a_particular_loss_under_pressure_retains_the_qualification_needed_in_comparing_its_voluntariness_to_enjoyment:
  fixes chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and underDuress atEase :: "'s"
    and loss :: "'a"
  assumes "chooses underDuress loss"
    "refuses atEase loss"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
  shows "chooses underDuress loss \<and> \<not> chooses atEase loss \<and> underDuress \<noteq> atEase"
  by (rule an_action_chosen_under_pressure_can_still_be_refused_in_the_absence_of_that_pressure[where pressure=underDuress and calm=atEase and chooses=chooses and refuses=refuses]) (use assms in auto)+

lemma the_common_good_and_the_difficulty_of_resistance_can_order_the_two_failures_differently:
  fixes greaterLossToCommonGood moreBlameGivenPressure :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and timidity intemperance :: "'v"
  assumes "greaterLossToCommonGood timidity intemperance"
    "moreBlameGivenPressure intemperance timidity"
    "\<forall> x y. moreBlameGivenPressure x y \<longrightarrow> \<not> moreBlameGivenPressure y x"
  shows "\<not> (\<forall> x y. greaterLossToCommonGood x y \<longrightarrow> moreBlameGivenPressure x y)"
  by (rule difficulty_and_the_dignity_of_the_good_can_rank_temperance_and_justice_in_different_orders[where harder=greaterLossToCommonGood and better=moreBlameGivenPressure and temperance=timidity and justice=intemperance]) (use assms in auto)+

lemma the_difficulty_of_resisting_pleasure_relative_to_anger_leaves_room_for_a_still_stronger_fear_for_ones_life:
  fixes ordinaryAnger attractionToPleasure fearForLife :: "nat"
  assumes "ordinaryAnger < attractionToPleasure"
    "attractionToPleasure < fearForLife"
  shows "ordinaryAnger < fearForLife \<and> \<not> fearForLife \<le> attractionToPleasure"
  using assms by auto

lemma opposing_preferences_over_the_general_end_and_the_particular_act_do_not_give_the_same_ranking_of_voluntariness: "\<exists>(general::bool \<Rightarrow> bool) (particular::bool \<Rightarrow> bool). general True \<and> \<not> particular True \<and> \<not> general False \<and> particular False"
  by (rule exI[where x=id], rule exI[where x=Not]) simp

lemma the_existence_of_a_graver_wrong_excludes_greatest_reproach_only_on_the_assumption_that_reproach_tracks_gravity:
  fixes gravity reproach :: "'a \<Rightarrow> nat"
    and intemperance graverWrong :: "'a"
  assumes "gravity intemperance < gravity graverWrong"
    "\<forall> x y. gravity x < gravity y \<longrightarrow> reproach x < reproach y"
  shows "\<not> (\<forall> a. reproach a \<le> reproach intemperance)"
  using assms by (meson not_less)

lemma the_frequency_of_a_fault_can_reduce_felt_shame_given_an_additional_connection_to_public_opinion:
  fixes moreFrequent lessPublicShame :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ordinary rare :: "'a"
  assumes "moreFrequent ordinary rare"
    "\<forall> x y. moreFrequent x y \<longrightarrow> lessPublicShame x y"
  shows "lessPublicShame ordinary rare"
  using assms by blast

lemma an_example_outside_aristotles_named_class_can_defeat_an_unrestricted_upper_bound_on_reproach:
  fixes ordinaryHumanPassion :: "'a \<Rightarrow> bool"
    and reproach :: "'a \<Rightarrow> nat"
    and intemperance exceptionalCase :: "'a"
  assumes "ordinaryHumanPassion intemperance"
    "reproach intemperance < reproach exceptionalCase"
  shows "ordinaryHumanPassion intemperance \<and> \<not> (\<forall> a. reproach a \<le> reproach intemperance)"
  using assms by (meson not_less)

lemma the_lack_of_visible_rational_order_supplies_the_ground_for_aristotles_ascription_of_reproach:
  fixes obscuresReason lacksBeauty reproachable :: "'a \<Rightarrow> bool"
    and excess :: "'a"
  assumes "obscuresReason excess"
    "\<forall> a. obscuresReason a \<longrightarrow> lacksBeauty a"
    "\<forall> a. lacksBeauty a \<longrightarrow> reproachable a"
  shows "reproachable excess"
  by (rule the_loss_of_rational_measure_explains_a_ground_of_reproach[where excess=excess and obscuresRationalMeasure=obscuresReason and lacksMoralBeauty=lacksBeauty and reproachable=reproachable]) (use assms in auto)+

lemma gregory_can_ascribe_greater_infamy_and_lesser_guilt_to_the_same_fault_when_the_two_judgments_answer_different_questions: "\<exists>(guilt::bool \<Rightarrow> nat) (infamy::bool \<Rightarrow> nat). guilt False < guilt True \<and> infamy True < infamy False"
  by (rule exI[where x="\<lambda>x. if x then 4 else 1"], rule exI[where x="\<lambda>x. if x then 2 else 3"]) simp

lemma a_change_in_public_shame_under_custom_can_occur_while_the_kind_of_act_and_its_intrinsic_evaluation_stay_fixed:
  fixes judged :: "'c \<Rightarrow> 'a \<Rightarrow> nat"
    and intrinsic :: "'a \<Rightarrow> nat"
    and familiar unfamiliar :: "'c"
    and sameAct :: "'a"
  assumes "judged familiar sameAct < judged unfamiliar sameAct"
  shows "\<not> (\<forall> c. judged c sameAct = intrinsic sameAct)"
  using assms by fastforce

lemma the_bound_on_reproach_among_ordinary_passions_does_not_bound_what_aquinas_classes_beyond_that_domain:
  fixes ordinary :: "'a \<Rightarrow> bool"
    and estimate :: "'a \<Rightarrow> nat"
    and intemperance furtherCase :: "'a"
  assumes "\<forall> a. ordinary a \<longrightarrow> estimate a \<le> estimate intemperance"
    "estimate intemperance < estimate furtherCase"
  shows "\<not> ordinary furtherCase"
  using assms by (meson not_less)

end
