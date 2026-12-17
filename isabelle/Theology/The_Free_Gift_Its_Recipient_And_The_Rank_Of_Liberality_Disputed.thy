theory The_Free_Gift_Its_Recipient_And_The_Rank_Of_Liberality_Disputed
  imports The_Proper_Use_Of_Wealth_And_The_Givers_Disposition_Disputed
begin

lemma the_objection_from_prudence_presupposes_that_retaining_resources_is_always_more_prudent_than_giving:
  fixes prudent prefersGiving :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prudent act"
    "\<forall> a. prudent a \<longrightarrow> \<not> prefersGiving a"
  shows "\<not> prefersGiving act"
  using assms by blast

lemma the_inference_from_regretting_a_gift_requires_that_the_liberal_person_should_welcome_every_gift_without_qualification:
  fixes principallyGives regretsSomeGift :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "regretsSomeGift giver"
    "\<forall> p. principallyGives p \<longrightarrow> \<not> regretsSomeGift p"
  shows "\<not> principallyGives giver"
  using assms by blast

lemma the_objection_from_not_asking_others_for_money_requires_using_every_available_means_to_a_principal_end:
  fixes principallyGives solicits :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "\<not> solicits giver"
    "\<forall> p. principallyGives p \<longrightarrow> solicits p"
  shows "\<not> principallyGives giver"
  using assms by blast

lemma the_priority_of_self_provision_would_set_the_principal_act_of_liberality_only_if_its_order_fixed_the_order_of_virtue:
  fixes priorDuty chiefExercise :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and expense gift :: "'a"
  assumes "priorDuty expense gift"
    "\<forall> a b. priorDuty a b \<longrightarrow> chiefExercise a b"
  shows "chiefExercise expense gift"
  using assms by blast

lemma aristotles_praise_of_giving_identifies_the_principal_exercise_of_liberality_in_his_account:
  fixes especiallyPraised chiefExercise :: "'a \<Rightarrow> bool"
    and giving :: "'a"
  assumes "especiallyPraised giving"
    "\<forall> a. especiallyPraised a \<longrightarrow> chiefExercise a"
  shows "chiefExercise giving"
  using assms by blast

lemma removing_an_obstacle_to_giving_does_not_suffice_for_possession_of_the_virtue:
  fixes unobstructed stableLiberalDisposition :: "'p \<Rightarrow> bool"
    and heir :: "'p"
  assumes "unobstructed heir"
    "\<not> stableLiberalDisposition heir"
  shows "\<not> (\<forall> p. unobstructed p \<longrightarrow> stableLiberalDisposition p)"
  using assms by blast

lemma a_transfer_to_one_recipient_can_exhaust_what_was_needed_to_give_to_another:
  fixes budget reserved :: nat
  assumes "0 < reserved"
  shows "budget - budget < reserved"
  using assms by simp

lemma giving_from_the_yield_of_ones_own_goods_can_be_prepared_without_soliciting_others:
  fixes tendsResources canGive solicits :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "tendsResources giver"
    "\<forall> p. tendsResources p \<longrightarrow> canGive p"
    "\<not> solicits giver"
  shows "\<exists> p. canGive p \<and> \<not> solicits p"
  using assms by blast

lemma a_natural_inclination_toward_personal_expense_does_not_determine_what_liberality_adds:
  fixes naturalProvision extendsToOther :: "'a \<Rightarrow> bool"
    and expense gift :: "'a"
  assumes "naturalProvision expense \<and> \<not> extendsToOther expense"
    "extendsToOther gift"
  shows "naturalProvision expense \<and> gift \<noteq> expense"
  using assms by metis

lemma an_inverse_relation_between_strict_indebtedness_and_free_giving_challenges_only_a_strict_classification_under_justice:
  fixes freeGift alreadyDue :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "freeGift gift"
    "\<not> alreadyDue gift"
  shows "\<not> (\<forall> a. freeGift a \<longrightarrow> alreadyDue a)"
  using assms by blast

lemma concerning_the_passions_implies_a_relation_to_temperance_only_if_all_passions_relevant_to_liberality_fall_under_it:
  fixes moderatesPassion belongsToTemperance :: "'v \<Rightarrow> bool"
    and liberality :: "'v"
  assumes "moderatesPassion liberality"
    "\<forall> v. moderatesPassion v \<longrightarrow> belongsToTemperance v"
  shows "belongsToTemperance liberality"
  using assms by blast

lemma an_act_shared_with_mercy_transfers_its_classification_only_under_a_common_formal_ground:
  fixes fittingGift fromCharity :: "'a \<Rightarrow> bool"
    and donation :: "'a"
  assumes "fittingGift donation"
    "\<forall> a. fittingGift a \<longrightarrow> fromCharity a"
  shows "fromCharity donation"
  using assms by blast

lemma ambroses_account_of_human_society_places_beneficence_under_a_shared_social_description_with_justice:
  fixes supportsSociety :: "'v \<Rightarrow> bool"
    and liberality beneficence :: "'v"
  assumes "supportsSociety beneficence"
    "liberality = beneficence"
  shows "supportsSociety liberality"
  using assms by blast

lemma a_gift_can_meet_a_moral_claim_of_fittingness_while_involving_no_strict_repayment:
  fixes fromOwn alreadyDue repayment :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "fromOwn gift"
    "\<not> alreadyDue gift"
    "\<forall> a. repayment a \<longrightarrow> alreadyDue a"
  shows "\<exists> a. fromOwn a \<and> \<not> repayment a"
  by (rule a_free_gift_of_ones_own_differs_from_returning_the_recipients_due[where alreadyOwed=alreadyDue and gift=gift]) (use assms in auto)+

lemma desire_for_money_need_not_be_a_desire_for_bodily_pleasure_in_the_specific_sense_of_temperance:
  fixes desiresMoney bodilyPleasure :: "'a \<Rightarrow> bool"
    and attachment :: "'a"
  assumes "desiresMoney attachment"
    "\<not> bodilyPleasure attachment"
  shows "\<not> (\<forall> a. desiresMoney a \<longrightarrow> bodilyPleasure a)"
  using assms by blast

lemma giving_fittingly_to_a_stranger_can_express_freedom_from_attachment_without_presupposing_intimate_friendship:
  fixes liberalGift existingIntimacy :: "'g \<Rightarrow> bool"
    and giftToStranger :: "'g"
  assumes "liberalGift giftToStranger"
    "\<not> existingIntimacy giftToStranger"
  shows "\<not> (\<forall> g. liberalGift g \<longrightarrow> existingIntimacy g)"
  using assms by blast

lemma ranking_liberality_from_the_description_in_james_of_divine_giving_requires_a_comparison_of_the_relevant_likenesses:
  fixes moreLikeGod greaterVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberality other :: "'v"
  assumes "moreLikeGod liberality other"
    "\<forall> v w. moreLikeGod v w \<longrightarrow> greaterVirtue v w"
  shows "greaterVirtue liberality other"
  using assms by blast

lemma the_inference_from_the_diffusiveness_of_the_good_to_supreme_rank_requires_giving_money_to_exhaust_diffusion:
  fixes highestDiffusion highestGood greatestVirtue :: "'v \<Rightarrow> bool"
    and liberality :: "'v"
  assumes "highestDiffusion liberality"
    "\<forall> v. highestDiffusion v \<longrightarrow> highestGood v"
    "\<forall> v. highestGood v \<longrightarrow> greatestVirtue v"
  shows "greatestVirtue liberality"
  using assms by blast

lemma the_popularity_of_the_generous_establishes_rank_only_if_usefulness_and_excellence_rank_virtues_alike:
  fixes moreLoved higherRank :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberal other :: "'v"
  assumes "moreLoved liberal other"
    "\<forall> v w. moreLoved v w \<longrightarrow> higherRank v w"
  shows "higherRank liberal other"
  using assms by blast

lemma ambroses_comparison_of_justice_and_liberality_distinguishes_higher_rank_from_greater_popularity:
  fixes moreWelcome ranksHigher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice liberal :: "'v"
  assumes "moreWelcome liberal justice"
    "ranksHigher justice liberal"
    "\<forall> a b. ranksHigher a b \<longrightarrow> \<not> ranksHigher b a"
  shows "\<not> (\<forall> a b. moreWelcome a b \<longrightarrow> ranksHigher a b)"
  using assms by blast

lemma divine_giving_in_james_is_related_to_love_of_the_recipient_under_the_aspect_aquinas_attributes_to_charity:
  fixes fromLoveOfRecipient reflectsCharity :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "fromLoveOfRecipient gift"
    "\<forall> a. fromLoveOfRecipient a \<longrightarrow> reflectsCharity a"
  shows "reflectsCharity gift"
  using assms by blast

lemma every_virtue_can_issue_in_its_own_act_while_the_goods_of_those_acts_differ_in_rank:
  fixes issuesIn :: "'v \<Rightarrow> 'g"
    and better :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and liberal other :: "'v"
  assumes "better (issuesIn other) (issuesIn liberal)"
    "\<forall> x. \<not> better x x"
  shows "issuesIn other \<noteq> issuesIn liberal"
  using assms by metis

lemma broad_usefulness_of_liberality_does_not_determine_its_rank_by_the_good_proper_to_the_virtue:
  fixes moreUseful higherByProperGood :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberality other :: "'v"
  assumes "moreUseful liberality other"
    "higherByProperGood other liberality"
    "\<forall> a b. higherByProperGood a b \<longrightarrow> \<not> higherByProperGood b a"
  shows "\<not> (\<forall> a b. moreUseful a b \<longrightarrow> higherByProperGood a b)"
  by (rule broad_secondary_usefulness_does_not_alone_determine_a_virtues_rank[where liberal=liberality and other=other]) (use assms in auto)+

end
