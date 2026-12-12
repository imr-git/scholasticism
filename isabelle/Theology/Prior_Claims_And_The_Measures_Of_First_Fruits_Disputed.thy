theory Prior_Claims_And_The_Measures_Of_First_Fruits_Disputed
  imports Promises_Administration_And_The_Use_Of_Offerings_Disputed
begin

lemma the_deuteronomic_exclusion_challenges_an_inference_from_civil_possession_to_ritual_eligibility:
  fixes civilTitle eligibleUnderPrecept :: "'g \<Rightarrow> bool"
    and earnings :: "'g"
  assumes "civilTitle earnings"
    "\<not> eligibleUnderPrecept earnings"
  shows "\<not> (\<forall> g. civilTitle g \<longrightarrow> eligibleUnderPrecept g)"
  using assms by blast

lemma a_just_sale_can_confer_title_even_where_a_ritual_rule_restricts_the_use_of_the_price:
  fixes fromJustSale lawfulTitle mayOfferUnderOldRule :: "'g \<Rightarrow> bool"
    and price :: "'g"
  assumes "fromJustSale price"
    "\<forall> g. fromJustSale g \<longrightarrow> lawfulTitle g"
    "\<not> mayOfferUnderOldRule price"
  shows "lawfulTitle price \<and> \<not> mayOfferUnderOldRule price"
  using assms by blast

lemma malachis_example_distinguishes_possession_of_an_animal_from_its_ritual_fitness:
  fixes lawfullyOwned meetsRitualCondition admissibleForRite :: "'g \<Rightarrow> bool"
    and animal :: "'g"
  assumes "lawfullyOwned animal"
    "\<not> meetsRitualCondition animal"
    "\<forall> g. admissibleForRite g \<longrightarrow> meetsRitualCondition g"
  shows "lawfullyOwned animal \<and> \<not> admissibleForRite animal"
  using assms by blast

lemma proverbs_invites_honor_from_ones_own_possessions_under_the_description_of_substance:
  fixes lawfullyPossessed partOfOwnSubstance inScopeOfProverb :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "lawfullyPossessed good"
    "\<forall> g. lawfullyPossessed g \<longrightarrow> partOfOwnSubstance g"
    "\<forall> g. partOfOwnSubstance g \<longrightarrow> inScopeOfProverb g"
  shows "inScopeOfProverb good"
  using assms by blast

lemma aquinas_distinguishes_a_former_ritual_ground_from_a_later_concern_about_public_approval_of_wrongdoing:
  fixes currentRitualBar wouldSuggestApproval declineOnThatGround :: "'g \<Rightarrow> bool"
    and earnings :: "'g"
  assumes "\<not> currentRitualBar earnings"
    "wouldSuggestApproval earnings"
    "\<forall> g. wouldSuggestApproval g \<longrightarrow> declineOnThatGround g"
  shows "declineOnThatGround earnings \<and> \<not> currentRitualBar earnings"
  using assms by blast

lemma the_special_rule_about_the_price_of_a_dog_does_not_generalize_to_every_animal_classed_as_unclean:
  fixes classedUnclean redeemable :: "'a \<Rightarrow> bool"
    and otherAnimal :: "'a"
  assumes "classedUnclean otherAnimal"
    "redeemable otherAnimal"
  shows "\<not> (\<forall> a. classedUnclean a \<longrightarrow> \<not> redeemable a)"
  using assms by blast

lemma a_prior_vow_can_make_an_otherwise_owned_substitute_inadequate_to_the_actual_obligation:
  fixes owned meetsVow maySubstituteForVowedGift :: "'g \<Rightarrow> bool"
    and substitute :: "'g"
  assumes "owned substitute"
    "\<not> meetsVow substitute"
    "\<forall> g. maySubstituteForVowedGift g \<longrightarrow> meetsVow g"
  shows "owned substitute \<and> \<not> maySubstituteForVowedGift substitute"
  using assms by blast

lemma the_objection_from_the_firstborn_depends_on_classifying_the_first_fruits_duty_as_wholly_ceremonial:
  fixes solelyCeremonial bindingInNewLaw :: "'r \<Rightarrow> bool"
    and firstFruitsRule :: "'r"
  assumes "solelyCeremonial firstFruitsRule"
    "\<forall> r. solelyCeremonial r \<longrightarrow> \<not> bindingInNewLaw r"
  shows "\<not> bindingInNewLaw firstFruitsRule"
  using assms by blast

lemma the_objection_from_the_gift_of_the_land_restricts_the_profession_to_its_historical_beneficiaries:
  fixes receivedPromisedLand owesFirstFruits :: "'p \<Rightarrow> bool"
    and otherPeople :: "'p"
  assumes "\<not> receivedPromisedLand otherPeople"
    "\<forall> p. owesFirstFruits p \<longrightarrow> receivedPromisedLand p"
  shows "\<not> owesFirstFruits otherPeople"
  using assms by blast

lemma the_objection_from_an_unspecified_quantity_requires_an_exact_rate_for_any_binding_obligation:
  fixes exactRateWritten generalDuty :: "'r \<Rightarrow> bool"
    and firstFruits :: "'r"
  assumes "\<not> exactRateWritten firstFruits"
    "\<forall> r. generalDuty r \<longrightarrow> exactRateWritten r"
  shows "\<not> generalDuty firstFruits"
  using assms by blast

lemma the_canonical_authority_cited_in_the_contrary_associates_first_fruits_with_ministerial_support:
  fixes listedInCanon assignedToMinisters :: "'g \<Rightarrow> bool"
    and firstFruits :: "'g"
  assumes "listedInCanon firstFruits"
    "\<forall> g. listedInCanon g \<longrightarrow> assignedToMinisters g"
  shows "assignedToMinisters firstFruits"
  using assms by blast

lemma gratitude_for_a_benefit_already_received_has_a_different_temporal_object_from_a_sign_of_a_future_event:
  fixes chosenFirstFruit offeredInThanks acknowledgesGift :: "'g \<Rightarrow> bool"
    and harvest :: "'g"
  assumes "chosenFirstFruit harvest"
    "\<forall> g. chosenFirstFruit g \<longrightarrow> offeredInThanks g"
    "\<forall> g. offeredInThanks g \<longrightarrow> acknowledgesGift g"
  shows "acknowledgesGift harvest"
  using assms by (rule first_fruits_particularize_the_acknowledgment_of_a_received_good)

lemma gratitude_for_the_harvest_extends_beyond_the_recipients_of_the_particular_promise_of_land:
  fixes receivedPromisedLand receivesProduce hasGroundForThanks :: "'p \<Rightarrow> bool"
    and otherCommunity :: "'p"
  assumes "\<not> receivedPromisedLand otherCommunity"
    "receivesProduce otherCommunity"
    "\<forall> p. receivesProduce p \<longrightarrow> hasGroundForThanks p"
  shows "hasGroundForThanks otherCommunity \<and> \<not> receivedPromisedLand otherCommunity"
  using assms by blast

lemma the_two_traditional_bounds_give_two_and_three_units_in_a_harvest_of_one_hundred_twenty:
  "(120 :: nat) div 60 = 2 \<and> (120 :: nat) div 40 = 3 \<and> (120 :: nat) div 60 < 120 div 40"
  by simp

end
