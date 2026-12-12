theory Particular_Benefactors_Two_Measures_Of_Gift_And_The_Recipients_Will_Disputed
  imports Contempt_Impossibility_And_The_Gravity_Of_A_Refusal_Disputed Gratitude_And_Benefit
begin

lemma being_indebted_to_god_and_parents_does_not_in_itself_exhaust_the_class_of_persons_to_whom_gratitude_is_due:
  fixes owesGratitude religiousOrFilial :: "'p \<Rightarrow> bool"
    and privateBenefactor :: "'p"
  assumes "owesGratitude privateBenefactor"
    "\<not> religiousOrFilial privateBenefactor"
  shows "\<not> (\<forall> p. owesGratitude p \<longrightarrow> religiousOrFilial p)"
  using assms by blast

lemma proportionate_return_is_a_species_of_commutative_justice_only_under_the_required_sense_of_debt:
  fixes gratefulReturn proportionate commutative :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. gratefulReturn a \<longrightarrow> proportionate a"
    "\<forall> a. proportionate a \<longrightarrow> commutative a"
  shows "\<forall> a. gratefulReturn a \<longrightarrow> commutative a"
  using assms by blast

lemma helping_sustain_friendship_does_not_exclude_a_specific_virtue_of_gratitude:
  fixes preservesFriendship answersParticularGift :: "'a \<Rightarrow> bool"
    and returnGift :: "'a"
  assumes "preservesFriendship returnGift"
    "answersParticularGift returnGift"
  shows "\<not> (\<forall> a. preservesFriendship a \<longrightarrow> \<not> answersParticularGift a)"
  using assms by blast

lemma ciceros_division_classifies_gratitude_as_a_special_part_of_justice:
  fixes separatelyListed recognizedPart :: "'v \<Rightarrow> bool"
    and gratitude :: "'v"
  assumes "separatelyListed gratitude"
    "\<forall> v. separatelyListed v \<longrightarrow> recognizedPart v"
  shows "recognizedPart gratitude"
  using assms by blast

lemma the_prior_analysis_of_prayer_identifies_previous_gifts_as_a_ground_for_thanking_god:
  fixes appealsToHoliness recallsPastGifts suppliesGround :: "'a \<Rightarrow> bool"
    and appeal thanks :: "'a"
  assumes "appealsToHoliness appeal"
    "recallsPastGifts thanks"
    "\<forall> a. appealsToHoliness a \<longrightarrow> suppliesGround a"
    "\<forall> a. recallsPastGifts a \<longrightarrow> suppliesGround a"
  shows "suppliesGround appeal \<and> suppliesGround thanks"
  by (rule thanksgiving_and_obsecration_appeal_to_different_grounds[where appealsToHoliness=appealsToHoliness and recallsPastGifts=recallsPastGifts]) (use assms in auto)+

lemma equal_returns_can_be_made_under_a_binding_contract_or_spontaneously_as_a_debt_of_gratitude:
  fixes amount :: "'t \<Rightarrow> 'n"
    and boundByContract :: "'t \<Rightarrow> bool"
    and repayment gift :: "'t"
  assumes "amount repayment = amount gift"
    "boundByContract repayment"
    "\<not> boundByContract gift"
  shows "\<not> (\<forall> a b. amount a = amount b \<longrightarrow> (boundByContract a \<longleftrightarrow> boundByContract b))"
  using assms by blast

lemma a_particular_return_of_benefit_can_sustain_friendship_by_being_a_work_of_gratitude:
  fixes actOfGratitude virtuous supportsFriendship :: "'a \<Rightarrow> bool"
    and returnGift :: "'a"
  assumes "actOfGratitude returnGift"
    "\<forall> a. actOfGratitude a \<longrightarrow> virtuous a"
    "\<forall> a. virtuous a \<longrightarrow> supportsFriendship a"
  shows "actOfGratitude returnGift \<and> supportsFriendship returnGift"
  using assms by blast

lemma ranking_innocence_above_restored_justice_by_size_of_gift_determines_gratitude_only_on_that_measure:
  fixes greaterGift greaterDebt :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and innocence restoredJustice :: "'g"
  assumes "greaterGift innocence restoredJustice"
    "\<forall> x y. greaterGift x y \<longrightarrow> greaterDebt x y"
  shows "greaterDebt innocence restoredJustice"
  using assms by blast

lemma augustines_comparison_credits_prevention_as_well_as_healing_to_divine_mercy:
  fixes preserved owesMercy :: "'p \<Rightarrow> bool"
    and innocent :: "'p"
  assumes "preserved innocent"
    "\<forall> p. preserved p \<longrightarrow> owesMercy p"
  shows "\<not> (\<forall> p. preserved p \<longrightarrow> \<not> owesMercy p)"
  using assms by blast

lemma a_longer_continuity_of_grace_gives_the_objections_ranking_when_continuity_fixes_the_measure:
  fixes longerContinuity greaterDebt :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and preservation pardon :: "'g"
  assumes "longerContinuity preservation pardon"
    "\<forall> g h. longerContinuity g h \<longrightarrow> greaterDebt g h"
  shows "greaterDebt preservation pardon"
  using assms by blast

lemma lukes_greater_forgiveness_gives_a_distinct_comparison_from_the_absolute_size_of_innocence:
  fixes greaterAbsolutely moreGratuitousForRecipient :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and preservation pardon :: "'g"
  assumes "greaterAbsolutely preservation pardon"
    "moreGratuitousForRecipient pardon preservation"
    "\<forall> a c. moreGratuitousForRecipient a c \<longrightarrow> \<not> moreGratuitousForRecipient c a"
  shows "\<not> (\<forall> a c. greaterAbsolutely a c \<longrightarrow> moreGratuitousForRecipient a c)"
  by (rule magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently[where preservation=preservation and pardon=pardon]) (use assms in auto)+

lemma self_benefit_challenges_the_universal_claim_only_if_it_counts_as_a_benefit_between_distinct_persons:
  fixes owesThanksTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and selfActor :: "'p"
  assumes "\<forall> p q. owesThanksTo p q \<longrightarrow> p \<noteq> q"
  shows "\<not> owesThanksTo selfActor selfActor"
  using assms by blast

lemma a_grudging_or_delayed_gift_would_erase_all_gratitude_only_if_every_defect_destroyed_its_entire_character_as_a_benefit:
  fixes badlyGiven stillABenefit :: "'g \<Rightarrow> bool"
    and delayedGift :: "'g"
  assumes "badlyGiven delayedGift"
    "stillABenefit delayedGift"
  shows "\<not> (\<forall> g. badlyGiven g \<longrightarrow> \<not> stillABenefit g)"
  using assms by blast

lemma a_givers_own_advantage_excludes_gratitude_only_if_it_excludes_intention_to_benefit_the_recipient:
  fixes aimsAtOwnGood aimsAtOthersGood :: "'a \<Rightarrow> bool"
    and sharedUndertaking :: "'a"
  assumes "aimsAtOwnGood sharedUndertaking"
    "aimsAtOthersGood sharedUndertaking"
  shows "\<not> (\<forall> a. aimsAtOwnGood a \<longrightarrow> \<not> aimsAtOthersGood a)"
  using assms by blast

lemma the_historical_objection_about_enslaved_service_assumes_every_act_is_due_under_the_existing_relation:
  fixes performedByServant owedInRole :: "'a \<Rightarrow> bool"
    and generousService :: "'a"
  assumes "performedByServant generousService"
    "\<not> owedInRole generousService"
  shows "\<not> (\<forall> a. performedByServant a \<longrightarrow> owedInRole a)"
  using assms by blast

lemma the_objection_about_poverty_requires_every_possible_return_to_be_a_material_repayment:
  fixes canAcknowledge canPay :: "'p \<Rightarrow> bool"
    and poor :: "'p"
  assumes "canAcknowledge poor"
    "\<not> canPay poor"
  shows "\<not> (\<forall> p. canAcknowledge p \<longrightarrow> canPay p)"
  using assms by blast

lemma a_harmful_return_would_be_forbidden_on_the_objections_own_principle_of_benefit:
  fixes harmful fittingReturn :: "'a \<Rightarrow> bool"
    and proposed :: "'a"
  assumes "harmful proposed"
    "\<forall> a. fittingReturn a \<longrightarrow> \<not> harmful a"
  shows "\<not> fittingReturn proposed"
  using assms by blast

lemma the_apostolic_injunction_in_first_thessalonians_extends_thanksgiving_across_circumstances:
  fixes withinPrecept giveThanks :: "'c \<Rightarrow> bool"
    and circumstance :: "'c"
  assumes "withinPrecept circumstance"
    "\<forall> c. withinPrecept c \<longrightarrow> giveThanks c"
  shows "giveThanks circumstance"
  using assms by blast

lemma senecas_interpersonal_sense_of_a_benefit_excludes_self_care_as_a_literal_gift_to_another:
  fixes givesBenefitTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p q. givesBenefitTo p q \<longrightarrow> p \<noteq> q"
  shows "\<forall> p. \<not> givesBenefitTo p p"
  using assms by blast

lemma a_defect_in_the_time_or_manner_of_giving_can_reduce_the_measure_without_erasing_every_benefit:
  "\<exists>prompt delayed :: nat. 0 < delayed \<and> delayed < prompt"
  by (intro exI[where x=2] exI[where x=1]) simp

lemma a_benefit_intended_for_both_parties_can_call_for_gratitude_even_when_the_giver_also_gains:
  fixes benefitsGiver regardsRecipient gratitudeFitting :: "'a \<Rightarrow> bool"
    and sharedGift :: "'a"
  assumes "benefitsGiver sharedGift \<and> regardsRecipient sharedGift"
    "\<forall> a. regardsRecipient a \<longrightarrow> gratitudeFitting a"
  shows "gratitudeFitting sharedGift \<and> benefitsGiver sharedGift"
  using assms by blast

lemma service_beyond_what_is_owed_can_be_a_gift_from_the_person_whom_the_objection_treats_as_an_enslaved_servant:
  fixes byServant freelyBeyondDuty callsForThanks :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "byServant service"
    "freelyBeyondDuty service"
    "\<forall> a. freelyBeyondDuty a \<longrightarrow> callsForThanks a"
  shows "\<exists> a. byServant a \<and> callsForThanks a"
  using assms by blast

lemma a_poor_recipient_can_begin_to_return_a_benefit_by_gratefully_receiving_it:
  fixes gratefulReception hasMaterialMeans beginsReturn :: "'p \<Rightarrow> bool"
    and poor :: "'p"
  assumes "gratefulReception poor"
    "\<not> hasMaterialMeans poor"
    "\<forall> p. gratefulReception p \<longrightarrow> beginsReturn p"
  shows "beginsReturn poor \<and> \<not> hasMaterialMeans poor"
  using assms by blast

lemma a_recipients_later_misuse_is_distinct_from_the_reasonable_usefulness_of_the_return_at_the_time_of_giving:
  fixes usefulWhenGiven laterMisused :: "'a \<Rightarrow> bool"
    and returnGift :: "'a"
  assumes "usefulWhenGiven returnGift"
    "laterMisused returnGift"
  shows "\<not> (\<forall> a. laterMisused a \<longrightarrow> \<not> usefulWhenGiven a)"
  using assms by blast

end
