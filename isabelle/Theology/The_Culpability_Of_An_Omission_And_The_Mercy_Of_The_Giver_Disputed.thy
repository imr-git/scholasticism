theory The_Culpability_Of_An_Omission_And_The_Mercy_Of_The_Giver_Disputed
  imports Recognition_Acknowledgment_And_The_Limits_Of_Return_Disputed
begin

lemma excluding_venial_fault_from_perfect_ingratitude_need_not_exclude_an_imperfect_failure:
  fixes impedesAct perfectIngratitude :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "impedesAct lapse"
    "\<not> perfectIngratitude lapse"
  shows "\<not> (\<forall> a. impedesAct a \<longrightarrow> perfectIngratitude a)"
  using assms by blast

lemma the_argument_that_all_ingratitude_is_grave_treats_every_failure_to_act_from_charity_as_direct_opposition_to_it:
  fixes failsGratitude opposesCharity grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. failsGratitude a \<longrightarrow> opposesCharity a"
    "\<forall> a. opposesCharity a \<longrightarrow> grave a"
  shows "\<forall> a. failsGratitude a \<longrightarrow> grave a"
  using assms by blast

lemma senecas_advice_to_a_giver_entails_grave_fault_in_a_recipient_only_on_the_objections_interpretation_of_its_purpose:
  fixes giverDoesNotRecount recipientGravelyAtFault :: "'a \<Rightarrow> bool"
    and benefit :: "'a"
  assumes "giverDoesNotRecount benefit"
    "\<forall> a. giverDoesNotRecount a \<longrightarrow> recipientGravelyAtFault a"
  shows "recipientGravelyAtFault benefit"
  using assms by blast

lemma a_recipient_may_have_no_opportunity_to_identify_a_benefactor_while_receiving_real_aid:
  fixes receivedBenefit knowsGiver personallyThanked :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "receivedBenefit recipient"
    "\<not> knowsGiver recipient"
    "\<forall> p. personallyThanked p \<longrightarrow> knowsGiver p"
  shows "receivedBenefit recipient \<and> \<not> personallyThanked recipient"
  using assms by blast

lemma a_venial_failure_can_omit_an_act_of_service_without_being_ingratitude_in_its_full_sense:
  fixes omitsService perfectIngratitude :: "'a \<Rightarrow> bool"
    and venial :: "'a"
  assumes "omitsService venial"
    "\<not> perfectIngratitude venial"
  shows "\<exists> a. omitsService a \<and> \<not> perfectIngratitude a"
  using assms by blast

lemma omission_of_an_act_of_charity_need_not_destroy_the_habit_of_charity:
  fixes retainsCharity performsThisWork :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "retainsCharity person"
    "\<not> performsThisWork person"
  shows "\<not> (\<forall> p. (\<not> performsThisWork p) \<longrightarrow> \<not> retainsCharity p)"
  using assms by blast

lemma senecas_call_to_forget_a_gift_is_explained_as_refraining_from_boasting_about_it:
  fixes remembers boasts :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "remembers giver"
    "\<not> boasts giver"
  shows "\<not> (\<forall> p. (\<not> boasts p) \<longrightarrow> \<not> remembers p)"
  using assms by blast

lemma readiness_to_reciprocate_can_coexist_with_ignorance_of_the_benefactor:
  fixes knowsBenefactor readyIfInformed :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> knowsBenefactor recipient"
    "readyIfInformed recipient"
  shows "\<not> (\<forall> p. readyIfInformed p \<longrightarrow> knowsBenefactor p)"
  using assms by blast

lemma the_image_of_fading_hope_in_wisdom_yields_withdrawal_only_if_the_objectors_explanation_is_required:
  fixes fadingHope mustWithholdFrom :: "'p \<Rightarrow> bool"
    and ungrateful :: "'p"
  assumes "fadingHope ungrateful"
    "\<forall> p. fadingHope p \<longrightarrow> mustWithholdFrom p"
  shows "mustWithholdFrom ungrateful"
  using assms by blast

lemma the_objection_from_occasion_of_sin_depends_on_attributing_the_recipients_response_to_the_giver:
  fixes responseMisused suppliedOccasion culpableGift :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. responseMisused a \<longrightarrow> suppliedOccasion a"
    "\<forall> a. suppliedOccasion a \<longrightarrow> culpableGift a"
  shows "\<forall> a. responseMisused a \<longrightarrow> culpableGift a"
  using assms by blast

lemma the_objection_about_proportionate_punishment_requires_a_further_judgment_that_the_giver_must_impose_it:
  fixes deservesWithdrawal dutyToWithhold :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "deservesWithdrawal recipient"
    "\<forall> p. deservesWithdrawal p \<longrightarrow> dutyToWithhold p"
  shows "dutyToWithhold recipient"
  using assms by blast

lemma lukes_description_of_divine_kindness_to_the_ungrateful_supplies_the_contrarys_ground_of_imitation:
  fixes receivesDivineKindness reasonForHumanKindness :: "'p \<Rightarrow> bool"
    and ungrateful :: "'p"
  assumes "receivesDivineKindness ungrateful"
    "\<forall> p. receivesDivineKindness p \<longrightarrow> reasonForHumanKindness p"
  shows "reasonForHumanKindness ungrateful"
  using assms by blast

lemma a_judgment_of_what_the_recipient_deserves_can_differ_from_what_the_giver_should_do:
  fixes deservesBenefit giverShouldAid :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> deservesBenefit recipient"
    "giverShouldAid recipient"
  shows "\<not> (\<forall> p. giverShouldAid p \<longrightarrow> deservesBenefit p)"
  using assms by blast

lemma the_givers_offering_of_an_occasion_for_gratitude_and_the_recipients_occasion_for_ingratitude_are_distinct:
  fixes offeredForGratitude misused giverResponsibleForMisuse :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "offeredForGratitude gift"
    "misused gift"
    "\<not> giverResponsibleForMisuse gift"
  shows "offeredForGratitude gift \<and> \<not> (\<forall> a. misused a \<longrightarrow> giverResponsibleForMisuse a)"
  using assms by blast

lemma a_benefactor_can_seek_amendment_before_passing_a_punitive_judgment_on_an_unreturned_gift:
  fixes grateful opportunity hasReturned :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "grateful recipient"
    "\<not> opportunity recipient"
    "\<forall> p. hasReturned p \<longrightarrow> opportunity p"
  shows "\<not> (\<forall> p. (\<not> hasReturned p) \<longrightarrow> \<not> grateful p)"

proof -
  have exampleCase: "\<exists>p. grateful p \<and> \<not> hasReturned p"
    by (rule the_absence_of_a_return_cannot_alone_establish_ingratitude[where opportunity=opportunity and recipient=recipient]) (use assms in auto)+
  then show ?thesis by blast
qed

end
