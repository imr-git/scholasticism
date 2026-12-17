theory The_Creditor_The_Custodian_And_Their_Claims_Disputed
  imports Restitution_Judicial_Penalty_And_Prospective_Gain_Disputed
begin

lemma an_immediate_return_that_would_gravely_harm_the_recipient_or_another_is_an_exception_to_an_unrestricted_return_rule:
  fixes deposit harmfulReturn dueReturn :: "'a \<Rightarrow> bool"
    and exceptional :: "'a"
  assumes "deposit exceptional"
    "harmfulReturn exceptional"
    "\<forall> x. harmfulReturn x \<longrightarrow> \<not> dueReturn x"
  shows "\<not> (\<forall> x. deposit x \<longrightarrow> dueReturn x)"
  using assms by (rule an_exception_to_the_ordinary_return_of_a_deposit_can_be_judged_by_a_further_principle_of_justice)

lemma the_simoniacal_transfer_challenges_an_unrestricted_rule_that_the_original_giver_recover_every_payment:
  fixes receivedFromGiver giverMayRecover :: "'t \<Rightarrow> bool"
    and simoniacalPayment :: "'t"
  assumes "receivedFromGiver simoniacalPayment"
    "\<not> giverMayRecover simoniacalPayment"
  shows "\<not> (\<forall> t. receivedFromGiver t \<longrightarrow> giverMayRecover t)"
  using assms by blast

lemma the_impossibility_of_direct_return_to_an_unknown_owner_precludes_an_unrestricted_obligation_of_direct_delivery:
  fixes identifiable directReturnPossible directReturnRequired :: "'p \<Rightarrow> bool"
    and creditor :: "'p"
  assumes "\<not> identifiable creditor"
    "\<forall> p. directReturnPossible p \<longrightarrow> identifiable p"
    "\<forall> p. directReturnRequired p \<longrightarrow> directReturnPossible p"
  shows "\<not> directReturnRequired creditor"
  using assms by blast

lemma making_the_size_of_a_past_benefit_the_only_rule_for_payment_would_put_a_benefactor_before_the_creditor:
  fixes greaterBenefit higherPaymentPriority :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent creditor :: "'p"
  assumes "greaterBenefit parent creditor"
    "\<forall> p q. greaterBenefit p q \<longrightarrow> higherPaymentPriority p q"
  shows "higherPaymentPriority parent creditor"
  using assms by blast

lemma the_objection_about_an_ecclesial_administrator_depends_on_equating_custody_with_private_title:
  fixes custodian :: "'a \<Rightarrow> 'h"
    and privateTitle :: "'a \<Rightarrow> 'h"
    and beforeRepair afterRepair :: "'a"
  assumes "custodian beforeRepair = custodian afterRepair"
    "\<forall> x y. custodian x = custodian y \<longrightarrow> privateTitle x = privateTitle y"
  shows "privateTitle beforeRepair = privateTitle afterRepair"
  using assms by blast

lemma romans_thirteen_identifies_the_proper_recipient_by_whose_due_is_being_paid:
  fixes dueTo deliveredTo :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and rightRecipient :: "'p"
    and goods :: "'g"
  assumes "dueTo goods rightRecipient"
    "\<forall> g p. dueTo g p \<longrightarrow> deliveredTo g p"
  shows "\<exists> p. dueTo goods p \<and> deliveredTo goods p"
  using assms by (rule the_relevant_recipient_is_the_person_to_whom_the_thing_is_due)

lemma a_temporary_duty_to_withhold_a_harmful_return_leaves_the_owners_title_intact:
  fixes dueLater immediateReturn heldForOwner holderMayAppropriate :: "'g \<Rightarrow> bool"
    and deposit :: "'g"
  assumes "dueLater deposit \<and> \<not> immediateReturn deposit"
    "heldForOwner deposit"
    "\<forall> g. heldForOwner g \<longrightarrow> \<not> holderMayAppropriate g"
  shows "dueLater deposit \<and> \<not> immediateReturn deposit \<and> \<not> holderMayAppropriate deposit"
  using assms by blast

lemma forfeiture_of_the_givers_claim_does_not_entitle_the_recipient_to_retain_a_payment_unlawfully_received:
  fixes unlawfulReceipt giverMayRecover receiverMayRetain :: "'t \<Rightarrow> bool"
    and payment :: "'t"
  assumes "\<not> giverMayRecover payment"
    "unlawfulReceipt payment"
    "\<forall> t. unlawfulReceipt t \<longrightarrow> \<not> receiverMayRetain t"
  shows "\<not> giverMayRecover payment \<and> \<not> receiverMayRetain payment"
  using assms by blast

datatype creditor_circumstance = KnownHeir | UnknownAfterInquiry | DistantReachable | DistantUnreachable
datatype restitution_route = ToSuccessor | AlmsOnOwnersBehalf | SendToOwner | HoldForOwner
fun appropriate_route :: "creditor_circumstance \<Rightarrow> restitution_route" where
  "appropriate_route KnownHeir = ToSuccessor"
| "appropriate_route UnknownAfterInquiry = AlmsOnOwnersBehalf"
| "appropriate_route DistantReachable = SendToOwner"
| "appropriate_route DistantUnreachable = HoldForOwner"

lemma an_heir_and_an_unidentified_creditor_have_different_routes_of_restitution:
  "appropriate_route KnownHeir \<noteq> appropriate_route UnknownAfterInquiry \<and>
   appropriate_route DistantUnreachable \<noteq> appropriate_route UnknownAfterInquiry"
  by simp

lemma an_ordinary_gift_of_gratitude_must_respect_the_prior_title_of_the_person_owed_restitution:
  fixes owedInRestitution disposableAsOwn ownGift :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "owedInRestitution goods"
    "\<forall> g. owedInRestitution g \<longrightarrow> \<not> disposableAsOwn g"
    "\<forall> g. ownGift g \<longrightarrow> disposableAsOwn g"
  shows "\<not> ownGift goods"
  using assms by (rule a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms)

lemma the_same_ecclesial_administrator_can_hold_goods_as_a_private_claimant_or_as_custodian_for_an_institution:
  fixes holder beneficiary :: "'s \<Rightarrow> 'p"
    and beforeRepair afterRepair :: "'s"
    and administrator church :: "'p"
  assumes "holder beforeRepair = holder afterRepair"
    "beneficiary beforeRepair = administrator"
    "beneficiary afterRepair = church"
    "administrator \<noteq> church"
  shows "holder beforeRepair = holder afterRepair \<and> beneficiary beforeRepair \<noteq> beneficiary afterRepair"
  using assms by metis

lemma locating_the_entire_ground_of_restitution_in_present_possession_would_release_a_taker_who_no_longer_holds_the_goods:
  fixes holdsGoods liable :: "'p \<Rightarrow> bool"
    and originalTaker :: "'p"
  assumes "\<not> holdsGoods originalTaker"
    "\<forall> p. liable p \<longrightarrow> holdsGoods p"
  shows "\<not> liable originalTaker"
  using assms by blast

lemma the_objection_from_disclosure_requires_restitution_itself_to_entail_disclosure_to_other_people:
  fixes repair publicDisclosure required :: "'a \<Rightarrow> bool"
    and particularAct :: "'a"
  assumes "\<forall> a. repair a \<longrightarrow> publicDisclosure a"
    "\<forall> a. publicDisclosure a \<longrightarrow> \<not> required a"
    "repair particularAct"
  shows "\<not> required particularAct"
  using assms by blast

lemma an_entirely_repaired_loss_cannot_require_a_second_full_payment_to_the_same_creditor_on_account_of_that_one_loss:
  fixes fullyRepaired stillOutstanding furtherPaymentDue :: "'a \<Rightarrow> bool"
    and loss :: "'a"
  assumes "fullyRepaired loss"
    "\<forall> a. fullyRepaired a \<longrightarrow> \<not> stillOutstanding a"
    "\<forall> a. furtherPaymentDue a \<longrightarrow> stillOutstanding a"
  shows "\<not> furtherPaymentDue loss"
  using assms by blast

lemma the_contrary_assigns_damage_repair_to_the_person_who_caused_the_wrong_as_an_element_of_satisfaction:
  fixes causedWrong owesSatisfaction owesRepair :: "'p \<Rightarrow> bool"
    and taker :: "'p"
  assumes "causedWrong taker"
    "\<forall> p. causedWrong p \<longrightarrow> owesSatisfaction p"
    "\<forall> p. owesSatisfaction p \<longrightarrow> owesRepair p"
  shows "owesRepair taker"
  using assms by blast

lemma an_innocent_present_holder_and_the_person_who_wrongfully_caused_the_loss_can_have_distinct_grounds_of_liability:
  fixes holdsGoods causedWrong owesOnPossession owesOnAction :: "'p \<Rightarrow> bool"
    and holder taker :: "'p"
  assumes "holdsGoods holder"
    "causedWrong taker"
    "\<forall> p. holdsGoods p \<longrightarrow> owesOnPossession p"
    "\<forall> p. causedWrong p \<longrightarrow> owesOnAction p"
  shows "owesOnPossession holder \<and> owesOnAction taker"
  using assms by blast

lemma the_duty_to_restore_and_the_question_of_public_self_accusation_have_distinct_objects_in_the_reply:
  fixes owesRestitution owesConfession owesPublicAccusation :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "owesRestitution debtor \<and> owesConfession debtor"
    "\<not> owesPublicAccusation debtor"
  shows "\<exists> p. owesRestitution p \<and> owesConfession p \<and> \<not> owesPublicAccusation p"
  using assms by blast

lemma one_full_repair_leaves_no_further_shortfall_at_the_original_creditor:
  fixes owed originallyHeld :: nat
  assumes "originallyHeld \<le> owed"
  shows "owed - (originallyHeld + (owed - originallyHeld)) = 0"
proof -
  have restored: "meets_due owed (originallyHeld + (owed - originallyHeld))"
    using assms by (rule restoring_the_shortfall_reestablishes_equality)
  from restored show ?thesis unfolding meets_due_def by simp
qed

end
