theory Aquinas_SupplementAgentsAndSatisfaction
  imports Aquinas_SupplementMeritAndCommunion
begin

lemma if_no_petition_from_a_sinner_is_heard_and_every_effective_petition_is_heard_none_can_be_effective:
  fixes petition :: "'e"
    and heard effective :: "'e \<Rightarrow> bool"
  assumes "\<not> heard petition"
      "(\<forall> p. effective p \<longrightarrow> heard p)"
  shows "\<not> effective petition"
  using assms by blast

lemma a_messenger_who_displeases_principally_in_his_own_person_may_still_act_in_the_name_of_another:
  fixes envoy :: "'e"
    and personallyAccepted representsAnother :: "'e \<Rightarrow> bool"
  assumes "\<not> personallyAccepted envoy \<and> representsAnother envoy"
  shows "\<not> ((\<forall> s. representsAnother s \<longrightarrow> personallyAccepted s))"
  using assms by blast

lemma ineligibility_for_a_personal_gain_does_not_rule_out_every_benefit_to_another_beneficiary:
  fixes executor recipient :: "'e"
    and eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> eligible executor"
      "eligible recipient"
  shows "executor \<noteq> recipient"
  using assms by auto

lemma the_need_for_charity_to_inform_a_meritorious_act_implies_no_merit_in_the_sinners_own_right:
  fixes act :: "'e"
    and meritsPersonally informedPersonally :: "'e \<Rightarrow> bool"
  assumes "(\<forall> w. meritsPersonally w \<longrightarrow> informedPersonally w)"
      "\<not> informedPersonally act"
  shows "\<not> meritsPersonally act"
  using assms by blast

lemma uncertainty_about_the_executors_interior_state_does_not_entail_that_no_probable_judgment_can_be_made:
  fixes servant :: "'e"
    and certainlyKnown reasonablyEstimated :: "'e \<Rightarrow> bool"
  assumes "\<not> certainlyKnown servant \<and> reasonablyEstimated servant"
  shows "\<not> ((\<forall> p. \<not> certainlyKnown p \<longrightarrow> \<not> reasonablyEstimated p))"
  using assms by blast

lemma the_need_for_the_recipients_prior_capacity_does_not_on_its_own_make_every_offering_equally_effective:
  fixes giftOne giftTwo :: "'e"
    and beneficiaryEligible :: "'e \<Rightarrow> bool"
    and offeringValue :: "'e \<Rightarrow> nat"
  assumes "beneficiaryEligible giftOne \<and> beneficiaryEligible giftTwo"
      "offeringValue giftOne \<noteq> offeringValue giftTwo"
  shows "\<not> ((\<forall> x y. beneficiaryEligible x \<longrightarrow> beneficiaryEligible y \<longrightarrow> offeringValue x = offeringValue y))"
  using assms by blast

datatype standing_of_offering = SacramentalAct | PrivateAct | EcclesialOffice | CommissionedAct
record merit_of_agents =
 executor_in_charity :: bool
 principal_in_charity :: bool
fun has_ground_of_efficacy :: "merit_of_agents \<Rightarrow> standing_of_offering \<Rightarrow> bool" where
 "has_ground_of_efficacy a SacramentalAct = True" |
 "has_ground_of_efficacy a PrivateAct = executor_in_charity a" |
 "has_ground_of_efficacy a EcclesialOffice = True" |
 "has_ground_of_efficacy a CommissionedAct = (principal_in_charity a \<or> executor_in_charity a)"
lemma the_churchs_representative_and_a_commissioned_executor_supply_distinct_grounds_independent_of_the_executors_personal_merit:
 assumes "\<not> executor_in_charity a" "principal_in_charity a"
 shows "\<not> has_ground_of_efficacy a PrivateAct \<and> has_ground_of_efficacy a SacramentalAct \<and> has_ground_of_efficacy a EcclesialOffice \<and> has_ground_of_efficacy a CommissionedAct"
 using assms by simp

lemma a_petition_granted_out_of_mercy_is_a_counterexample_to_equating_every_grant_with_the_petitioners_merit:
  fixes petition :: "'e"
    and granted personallyMerited :: "'e \<Rightarrow> bool"
  assumes "granted petition \<and> \<not> personallyMerited petition"
  shows "\<not> ((\<forall> p. granted p \<longrightarrow> personallyMerited p))"
  using assms by blast

lemma the_one_represented_can_be_the_ground_of_acceptability_even_when_the_executor_lacks_it_personally:
  fixes executor principal act :: "'e"
    and actsFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and acceptsOnAccountOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actsFor executor principal"
      "acceptsOnAccountOf act principal"
      "\<not> acceptsOnAccountOf act executor"
  shows "actsFor executor principal \<and> principal \<noteq> executor"
  using assms by auto

lemma the_executors_personal_incapacity_blocks_their_gain_without_blocking_the_eligible_recipients_gain:
  fixes executor recipient :: "'e"
    and eligible gains :: "'e \<Rightarrow> bool"
  assumes "\<not> eligible executor"
      "(\<forall> p. gains p \<longrightarrow> eligible p)"
      "gains recipient"
  shows "\<not> gains executor \<and> gains recipient"
  using assms by blast

lemma the_same_commissioned_work_can_have_distinct_attributions_of_charity:
  fixes act executor principal :: "'e"
    and informedThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> informedThrough act executor"
      "informedThrough act principal"
  shows "(\<exists> p q. p \<noteq> q \<and> informedThrough act p \<and> \<not> informedThrough act q)"
  by (rule exI[of _ principal], rule exI[of _ executor]) (use assms in auto)

lemma judgment_from_fruits_can_be_probable_without_being_certain:
  fixes executor :: "'e"
    and credibleForService knownWithCertainty :: "'e \<Rightarrow> bool"
  assumes "credibleForService executor \<and> \<not> knownWithCertainty executor"
  shows "\<not> ((\<forall> p. credibleForService p \<longrightarrow> knownWithCertainty p))"
  using assms by blast

lemma eligibility_and_quality_of_the_offering_are_separate_conditions_of_assistance:
  fixes recipient work :: "'e"
    and eligible :: "'e \<Rightarrow> bool"
    and adequate :: "'e \<Rightarrow> bool"
    and helps :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> w p. helps w p \<longrightarrow> eligible p \<and> adequate w)"
      "helps work recipient"
  shows "eligible recipient \<and> adequate work"
  using assms by blast

lemma an_amount_exhausted_by_anothers_debt_cannot_also_cover_a_positive_personal_debt:
  fixes offering recipientDebt personalDebt :: "nat"
  assumes "offering = recipientDebt"
      "0 < personalDebt"
  shows "offering < recipientDebt + personalDebt"
  using assms by arith

lemma the_dominance_of_an_action_that_helped_two_equally_depends_on_its_actually_covering_both_debts:
  fixes capacity one other :: "nat"
  assumes "capacity = one"
      "0 < other"
  shows "\<not> one + other \<le> capacity"
  using assms by arith

lemma indefinite_extension_to_more_beneficiaries_fails_as_soon_as_total_positive_debts_exceed_the_offering:
  fixes available first second third :: "nat"
  assumes "available = first + second"
      "0 < third"
  shows "available < first + second + third"
  using assms by arith

lemma a_prayer_intended_for_another_can_have_a_distinct_benefit_for_its_author:
  fixes work actor recipient :: "'e"
    and offeredBy offeredFor benefits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "offeredBy work actor \<and> offeredFor work recipient \<and> benefits work actor"
  shows "(\<exists> w. offeredFor w recipient \<and> benefits w actor)"
  using assms by blast

lemma the_anointing_analogy_supports_shared_participation_without_equal_amounts_of_debt_discharge:
  fixes anointer sickPerson :: "'e"
    and sharesAnointing :: "'e \<Rightarrow> bool"
  assumes "sharesAnointing anointer \<and> sharesAnointing sickPerson"
  shows "sharesAnointing sickPerson \<and> sharesAnointing anointer"
  using assms by blast

lemma a_single_finite_satisfaction_cannot_pay_two_positive_debts_while_charitys_meritorious_effect_can_benefit_the_agent:
  fixes payment recipientDebt personalDebt :: "nat"
    and charityMerit :: "bool"
  assumes "payment = recipientDebt"
      "0 < personalDebt"
      "charityMerit"
  shows "\<not> recipientDebt + personalDebt \<le> payment \<and> charityMerit"
  using assms by auto

end
