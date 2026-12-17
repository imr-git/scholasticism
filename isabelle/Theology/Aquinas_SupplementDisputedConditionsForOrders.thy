theory Aquinas_SupplementDisputedConditionsForOrders
  imports Aquinas_SupplementOrdersAcrossASeparation
begin

lemma a_woman_prophet_supports_the_proposed_transfer_to_priesthood_only_if_the_two_offices_share_eligibility:
  fixes prophet :: "'e"
    and woman propheticGift eligibleForPriesthood :: "'e \<Rightarrow> bool"
  assumes "woman prophet \<and> propheticGift prophet"
      "(\<forall> x. propheticGift x \<longrightarrow> eligibleForPriesthood x)"
  shows "(\<exists> x. woman x \<and> eligibleForPriesthood x)"
  using assms by blast

lemma the_leadership_of_deborah_and_the_abbess_tests_an_exclusion_based_on_incapacity_for_any_leadership:
  fixes deborah :: "'e"
    and woman exercisesLeadership :: "'e \<Rightarrow> bool"
  assumes "woman deborah \<and> exercisesLeadership deborah"
  shows "\<not> ((\<forall> x. woman x \<longrightarrow> \<not> exercisesLeadership x))"
  using assms by blast

lemma a_common_spiritual_capacity_yields_the_same_eligibility_only_if_the_sign_has_no_independent_condition:
  fixes first second :: "'e"
    and holdsSpiritualCapacity receivesOrders :: "'e \<Rightarrow> bool"
  assumes "holdsSpiritualCapacity first \<and> holdsSpiritualCapacity second"
      "(\<forall> x. receivesOrders x \<longleftrightarrow> holdsSpiritualCapacity x)"
  shows "receivesOrders first \<longleftrightarrow> receivesOrders second"
  using assms by blast

lemma the_teaching_restriction_in_first_timothy_is_applied_to_ordinations_through_an_assumption_about_office:
  fixes candidate :: "'e"
    and candidateInCitedRestriction permittedPublicTeaching mayReceiveOrders :: "'e \<Rightarrow> bool"
  assumes "candidateInCitedRestriction candidate"
      "(\<forall> x. candidateInCitedRestriction x \<longrightarrow> \<not> permittedPublicTeaching x)"
      "(\<forall> x. mayReceiveOrders x \<longrightarrow> permittedPublicTeaching x)"
  shows "\<not> mayReceiveOrders candidate"
  using assms by blast

lemma the_tonsure_rule_can_establish_a_disciplinary_bar_without_demonstrating_sacramental_invalidity:
  fixes candidate :: "'e"
    and eligibleForTonsure ordinarilyPromotable :: "'e \<Rightarrow> bool"
  assumes "\<not> eligibleForTonsure candidate"
      "(\<forall> x. ordinarilyPromotable x \<longrightarrow> eligibleForTonsure x)"
  shows "\<not> ordinarilyPromotable candidate"
  using assms by blast

lemma a_woman_can_receive_prophecy_without_satisfying_the_historical_authors_distinct_account_of_the_ordinal_sign:
  fixes prophet :: "'e"
    and woman propheticGift qualifiesUnderOrdinalSign :: "'e \<Rightarrow> bool"
  assumes "woman prophet \<and> propheticGift prophet"
      "\<not> qualifiesUnderOrdinalSign prophet"
  shows "((\<exists> x. woman x \<and> propheticGift x)) \<and> \<not> ((\<forall> x. propheticGift x \<longrightarrow> qualifiesUnderOrdinalSign x))"
  using assms by blast

lemma leadership_by_delegation_or_in_temporal_affairs_does_not_by_itself_identify_the_priestly_office:
  fixes abbess deborah :: "'e"
    and delegatedLeads temporalLeads holdsPriestlyOffice :: "'e \<Rightarrow> bool"
  assumes "delegatedLeads abbess \<and> \<not> holdsPriestlyOffice abbess"
      "temporalLeads deborah \<and> \<not> holdsPriestlyOffice deborah"
  shows "\<not> ((\<forall> x. delegatedLeads x \<longrightarrow> holdsPriestlyOffice x)) \<and> \<not> ((\<forall> x. temporalLeads x \<longrightarrow> holdsPriestlyOffice x))"
  using assms by blast

lemma a_canonical_age_restriction_proves_invalidity_only_if_all_canonical_requisites_are_constitutive:
  fixes candidate :: "'e"
    and minimumAgeMet validlyReceives :: "'e \<Rightarrow> bool"
  assumes "\<not> minimumAgeMet candidate"
      "(\<forall> x. validlyReceives x \<longrightarrow> minimumAgeMet x)"
  shows "\<not> validlyReceives candidate"
  using assms by blast

lemma lack_of_capacity_for_marriage_implies_lack_of_capacity_for_orders_only_if_the_same_required_act_is_shared:
  fixes candidate :: "'e"
    and mayMarry mayReceiveOrders :: "'e \<Rightarrow> bool"
  assumes "\<not> mayMarry candidate"
      "(\<forall> x. mayReceiveOrders x \<longrightarrow> mayMarry x)"
  shows "\<not> mayReceiveOrders candidate"
  using assms by blast

lemma lack_of_present_exercise_excludes_a_power_only_if_power_and_exercise_must_be_simultaneous:
  fixes candidate :: "'e"
    and currentlyExercises possessesPower :: "'e \<Rightarrow> bool"
  assumes "\<not> currentlyExercises candidate"
      "(\<forall> x. possessesPower x \<longrightarrow> currentlyExercises x)"
  shows "\<not> possessesPower candidate"
  using assms by blast

lemma later_ministry_without_reconferral_counts_in_favor_of_the_original_conferral_under_the_historical_rule:
  fixes candidate :: "'e"
    and receivesAgain laterPermitted originalOrder :: "'e \<Rightarrow> bool"
  assumes "laterPermitted candidate \<and> \<not> receivesAgain candidate"
      "(\<forall> x. laterPermitted x \<longrightarrow> \<not> originalOrder x \<longrightarrow> receivesAgain x)"
  shows "originalOrder candidate"
  using assms by blast

lemma a_childs_reception_of_other_character_giving_sacraments_supports_orders_only_under_a_shared_eligibility_rule:
  fixes child :: "'e"
    and baptism orders :: "'f"
    and characterRite :: "'f \<Rightarrow> bool"
    and canReceive :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "characterRite baptism \<and> characterRite orders"
      "canReceive child baptism"
      "(\<forall> x r s. characterRite r \<longrightarrow> characterRite s \<longrightarrow> canReceive x r \<longrightarrow> canReceive x s)"
  shows "canReceive child orders"
  using assms by blast

lemma a_condition_of_lawful_promotion_can_fail_even_when_the_ordination_is_valid:
  fixes candidate :: "'e"
    and fulfillsPrecept validlyOrdained :: "'e \<Rightarrow> bool"
  assumes "validlyOrdained candidate \<and> \<not> fulfillsPrecept candidate"
  shows "\<not> ((\<forall> x. validlyOrdained x \<longrightarrow> fulfillsPrecept x))"
  using assms by blast

lemma a_sacrament_caused_by_consent_cannot_be_received_without_the_capacity_for_consent:
  fixes candidate :: "'e"
    and useOfReason consents marries :: "'e \<Rightarrow> bool"
  assumes "\<not> useOfReason candidate"
      "(\<forall> x. marries x \<longrightarrow> consents x)"
      "(\<forall> x. consents x \<longrightarrow> useOfReason x)"
  shows "\<not> marries candidate"
  using assms by blast

lemma a_power_can_precede_its_exercise_even_when_the_same_person_has_power_and_exercise:
  fixes earlier laterTime :: "'e"
    and hasPower exercisesPower :: "'e \<Rightarrow> bool"
  assumes "hasPower earlier \<and> \<not> exercisesPower earlier"
      "exercisesPower laterTime"
  shows "earlier \<noteq> laterTime \<and> \<not> ((\<forall> t. hasPower t \<longrightarrow> exercisesPower t))"
  using assms by metis

end
