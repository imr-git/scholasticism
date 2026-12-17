theory Play_And_Outward_Conduct
  imports Curiosity_And_Knowledge
begin

lemma a_gesture_can_fit_a_person_yet_fail_to_fit_an_occasion:
  fixes fitsPerson fitsOccasion fittingInAllRespects :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "fitsPerson gesture"
    "\<not> fitsOccasion gesture"
    "\<forall> a. fittingInAllRespects a \<longrightarrow> fitsOccasion a"
  shows "\<exists> a. fitsPerson a \<and> \<not> fittingInAllRespects a"
  using assms by blast

lemma fitting_play_can_restore_finite_powers_for_further_work:
  fixes refreshesAttention restoresCapacity servesGoodWork :: "'a \<Rightarrow> bool"
    and recreation :: "'a"
  assumes "refreshesAttention recreation"
    "\<forall> a. refreshesAttention a \<longrightarrow> restoresCapacity a"
    "\<forall> a. restoresCapacity a \<longrightarrow> servesGoodWork a"
  shows "servesGoodWork recreation"
  using assms by blast

lemma a_playful_purpose_does_not_remove_a_wrong_in_the_kind_of_act:
  fixes playful wrongfulMatter fittingPlay :: "'a \<Rightarrow> bool"
    and amusement :: "'a"
  assumes "playful amusement"
    "wrongfulMatter amusement"
    "\<forall> a. fittingPlay a \<longrightarrow> \<not> wrongfulMatter a"
  shows "\<exists> a. playful a \<and> \<not> fittingPlay a"
  using assms by blast

lemma a_defect_of_play_can_burden_other_people_in_common_life:
  fixes refusesFittingPlay burdensCompanions sociable :: "'a \<Rightarrow> bool"
    and refusal :: "'a"
  assumes "refusesFittingPlay refusal"
    "\<forall> a. refusesFittingPlay a \<longrightarrow> burdensCompanions a"
    "\<forall> a. sociable a \<longrightarrow> \<not> burdensCompanions a"
  shows "\<not> sociable refusal"
  using assms by blast

end
