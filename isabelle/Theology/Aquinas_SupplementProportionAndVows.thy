theory Aquinas_SupplementProportionAndVows
  imports Aquinas_SupplementCommentaryQuestionsOnMarriage
begin

lemma ranking_agent_above_patient_does_not_decide_whether_each_stands_in_the_same_proportion_to_the_respective_role:
  fixes agent patient :: "'e"
    and attributedDignity :: "'e \<Rightarrow> nat"
    and fulfillsOwnRole :: "'e \<Rightarrow> bool"
  assumes "attributedDignity patient < attributedDignity agent"
      "fulfillsOwnRole agent"
      "fulfillsOwnRole patient"
  shows "attributedDignity patient \<noteq> attributedDignity agent \<and> (fulfillsOwnRole agent \<and> fulfillsOwnRole patient)"
  using assms by auto

lemma a_difference_in_how_the_request_is_recognized_does_not_decide_equality_of_the_underlying_reciprocal_relation:
  fixes husband wife :: "'e"
    and ordinarilySpeaks reciprocalDuty :: "'e \<Rightarrow> bool"
  assumes "ordinarilySpeaks husband \<and> \<not> ordinarilySpeaks wife"
      "reciprocalDuty husband \<and> reciprocalDuty wife"
  shows "husband \<noteq> wife \<and> (reciprocalDuty husband \<and> reciprocalDuty wife)"
  using assms by auto

lemma the_genesis_argument_establishes_priority_only_relative_to_its_assigned_end:
  fixes helper helped :: "'e"
    and forSakeOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and priority :: "'e \<Rightarrow> nat"
  assumes "forSakeOf helper helped"
      "(\<forall> x y. forSakeOf x y \<longrightarrow> priority x < priority y)"
  shows "priority helper < priority helped"
  using assms by blast

lemma the_headship_argument_needs_an_independent_premise_if_it_is_to_exclude_all_reciprocity_in_office:
  fixes head member :: "'e"
    and dutyTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dutyTo head member \<and> dutyTo member head"
  shows "\<not> (dutyTo member head \<and> \<not> dutyTo head member)"
  using assms by blast

lemma pauls_parallel_clauses_assign_each_spouse_the_corresponding_claim_in_the_reciprocal_relation:
  fixes husband wife :: "'e"
    and claimOver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "claimOver wife husband"
      "claimOver husband wife"
  shows "(\<exists> x y. claimOver x y \<and> claimOver y x)"
  using assms by blast

lemma a_symmetric_relation_of_union_produces_corresponding_standing_for_the_two_parties:
  fixes first second :: "'e"
    and joined :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "joined first second"
      "(\<forall> x y. joined x y \<longrightarrow> joined y x)"
  shows "joined first second \<and> joined second first"
  using assms by blast

lemma doubling_two_distinct_quantities_preserves_the_same_proportion_without_equating_the_quantities:
  fixes a b :: nat
  shows "(2*a)*b = (2*b)*a \<and> (1 :: nat) \<noteq> 2"
  by (simp add: algebra_simps)

lemma both_the_agent_and_the_patient_can_stand_in_the_same_role_relative_relation_to_the_respective_operations:
  fixes agent patient agentsAct patientsReception :: "'e"
    and relatedToItsOwnOperation :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "relatedToItsOwnOperation agent agentsAct"
      "relatedToItsOwnOperation patient patientsReception"
  shows "(\<exists> a b x y. relatedToItsOwnOperation a x \<and> relatedToItsOwnOperation b y)"
  using assms by blast

lemma a_difference_accidental_to_the_evidence_of_a_request_does_not_establish_a_difference_in_every_duty:
  fixes first second :: "'e"
    and usuallyMakesExplicitRequest hasReciprocalDuty :: "'e \<Rightarrow> bool"
  assumes "usuallyMakesExplicitRequest first \<and> \<not> usuallyMakesExplicitRequest second"
      "hasReciprocalDuty second"
  shows "\<not> ((\<forall> x. hasReciprocalDuty x \<longrightarrow> usuallyMakesExplicitRequest x)) \<and> usuallyMakesExplicitRequest first"
  using assms by blast

lemma an_inequality_in_magnitude_does_not_negate_equality_of_proportion:
  fixes pair :: "'e"
    and equalInMagnitude equalInProportion :: "'e \<Rightarrow> bool"
  assumes "\<not> equalInMagnitude pair \<and> equalInProportion pair"
  shows "\<not> ((\<forall> x. \<not> equalInMagnitude x \<longrightarrow> \<not> equalInProportion x))"
  using assms by blast

lemma the_head_and_members_analogy_implies_reciprocal_service_if_each_owes_the_other_its_proper_function:
  fixes head members :: "'e"
    and owesService :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "owesService head members"
      "owesService members head"
  shows "owesService members head \<and> owesService head members"
  using assms by blast

lemma one_historical_concession_cannot_yield_a_general_permission_to_make_unilateral_vows_without_a_rule_extending_it:
  fixes exceptionalVow ordinaryVow :: "'e"
    and speciallyLicensed lawfulWithoutConsent :: "'e \<Rightarrow> bool"
  assumes "speciallyLicensed exceptionalVow"
      "speciallyLicensed exceptionalVow \<longrightarrow> lawfulWithoutConsent ordinaryVow"
  shows "lawfulWithoutConsent ordinaryVow"
  using assms by blast

lemma the_argument_that_consent_need_not_be_sought_uses_the_contested_premise_that_refusal_is_always_culpable:
  fixes caseAtIssue :: "'e"
    and mayWithholdConsent necessaryToAsk :: "'e \<Rightarrow> bool"
  assumes "\<not> mayWithholdConsent caseAtIssue"
      "(\<forall> x. necessaryToAsk x \<longrightarrow> mayWithholdConsent x)"
  shows "\<not> necessaryToAsk caseAtIssue"
  using assms by blast

lemma a_claim_that_one_may_forego_ones_own_request_does_not_itself_establish_a_power_to_waive_anothers_claim:
  fixes ownRequest othersClaim :: "'e"
    and controlledBySelf :: "'e \<Rightarrow> bool"
  assumes "controlledBySelf ownRequest"
      "\<not> controlledBySelf othersClaim"
  shows "ownRequest \<noteq> othersClaim"
  using assms by auto

lemma the_power_to_obey_an_established_superior_obligation_does_not_equal_the_power_to_create_a_new_unilateral_obligation:
  fixes existingService newVow :: "'e"
    and groundedInPriorDuty :: "'e \<Rightarrow> bool"
  assumes "groundedInPriorDuty existingService"
      "\<not> groundedInPriorDuty newVow"
  shows "existingService \<noteq> newVow"
  using assms by auto

lemma the_pauline_reading_conditions_even_temporary_abstinence_for_prayer_on_agreement_between_the_spouses:
  fixes temporaryAbstinence :: "'e"
    and agreed allowedUnderPaulineRule :: "'e \<Rightarrow> bool"
  assumes "\<not> agreed temporaryAbstinence"
      "(\<forall> x. allowedUnderPaulineRule x \<longrightarrow> agreed x)"
  shows "\<not> allowedUnderPaulineRule temporaryAbstinence"
  using assms by blast

lemma a_vow_cannot_dispose_of_an_entitlement_belonging_to_another_without_that_persons_agreement:
  fixes vow holder :: "'e"
    and affectsClaim holderConsents :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mayVow :: "'e \<Rightarrow> bool"
  assumes "affectsClaim vow holder"
      "\<not> holderConsents holder vow"
      "(\<forall> v p. affectsClaim v p \<longrightarrow> mayVow v \<longrightarrow> holderConsents p v)"
  shows "\<not> mayVow vow"
  using assms by blast

lemma the_special_institution_discussed_in_the_reply_is_neither_a_general_power_nor_an_automatic_inference_across_the_two_spouses:
  fixes husband wife :: "'e"
    and holdsSpecialLicense :: "'e \<Rightarrow> bool"
  assumes "holdsSpecialLicense husband \<and> \<not> holdsSpecialLicense wife"
  shows "\<not> ((\<forall> x. holdsSpecialLicense x)) \<and> holdsSpecialLicense husband"
  using assms by blast

lemma protecting_ones_own_claim_is_distinct_from_intending_to_hinder_anothers_spiritual_good:
  fixes refusal :: "'e"
    and protectsClaim intendsHindrance :: "'e \<Rightarrow> bool"
  assumes "protectsClaim refusal \<and> \<not> intendsHindrance refusal"
  shows "\<not> ((\<forall> x. protectsClaim x \<longrightarrow> intendsHindrance x))"
  using assms by blast

datatype opinion_on_unilateral_vows = DistinguishesOwnRequest | CountsBurdenOfRequest
datatype marital_renunciation = NeverRequest | NeverFulfill
fun permitted_by_opinion :: "opinion_on_unilateral_vows \<Rightarrow> marital_renunciation \<Rightarrow> bool" where
 "permitted_by_opinion DistinguishesOwnRequest NeverRequest = True" |
 "permitted_by_opinion _ _ = False"
lemma the_two_opinions_on_refraining_from_requests_agree_on_the_prohibition_of_unilateral_nonperformance:
 "(\<forall>opinion. \<not> permitted_by_opinion opinion NeverFulfill) \<and>
  permitted_by_opinion DistinguishesOwnRequest NeverRequest \<noteq> permitted_by_opinion CountsBurdenOfRequest NeverRequest"
 by (simp; metis opinion_on_unilateral_vows.exhaust permitted_by_opinion.simps)

lemma a_prior_service_obligation_limits_a_later_claim_only_within_the_scope_of_that_prior_obligation:
  fixes assigned extra :: "'e"
    and owedToSuperior maySuperiorPrevent :: "'e \<Rightarrow> bool"
  assumes "owedToSuperior assigned"
      "\<not> owedToSuperior extra"
      "(\<forall> x. maySuperiorPrevent x \<longrightarrow> owedToSuperior x)"
  shows "owedToSuperior assigned \<and> \<not> maySuperiorPrevent extra"
  using assms by blast

end
