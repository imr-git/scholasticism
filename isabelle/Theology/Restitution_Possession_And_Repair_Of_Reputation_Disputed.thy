theory Restitution_Possession_And_Repair_Of_Reputation_Disputed
  imports Common_Matter_And_Commensuration_In_Exchange_Disputed Justice_And_Restitution
begin

lemma a_return_called_restitution_without_a_present_due_would_challenge_inclusion_of_every_named_return_under_justice:
  fixes calledRestitution settlesDue :: "'a \<Rightarrow> bool"
    and transfer :: "'a"
  assumes "calledRestitution transfer"
    "\<not> settlesDue transfer"
  shows "\<not> (\<forall> a. calledRestitution a \<longrightarrow> settlesDue a)"
  using assms by blast

lemma requiring_identity_of_a_present_action_with_a_past_action_would_make_restitution_impossible_for_transient_deeds:
  fixes passed present literallyRestorable :: "'e \<Rightarrow> bool"
    and pastEvent :: "'e"
  assumes "passed pastEvent"
    "\<forall> e. passed e \<longrightarrow> \<not> present e"
    "\<forall> e. literallyRestorable e \<longrightarrow> present e"
  shows "\<not> literallyRestorable pastEvent"
  using assms by blast

lemma an_initial_underallocation_can_give_rise_to_restitution_although_the_original_task_was_distributive:
  fixes distributive shortfall requiresRepair :: "'a \<Rightarrow> bool"
    and allotment :: "'a"
  assumes "distributive allotment \<and> shortfall allotment"
    "\<forall> a. shortfall a \<longrightarrow> requiresRepair a"
  shows "distributive allotment \<and> requiresRepair allotment"
  using assms by blast

lemma restoring_anothers_holding_opposes_its_wrongful_removal_within_the_same_interpersonal_exchange:
  fixes removal :: "'a \<Rightarrow> bool"
    and repairs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and inExchange :: "'a \<Rightarrow> bool"
    and loss repair :: "'a"
  assumes "removal loss"
    "repairs repair loss"
    "\<forall> a b. removal b \<longrightarrow> repairs a b \<longrightarrow> inExchange a"
  shows "inExchange repair"
  using assms by blast

lemma returning_a_formerly_owned_thing_differs_from_restitution_if_the_former_owner_has_no_present_claim:
  fixes formerlyOwned currentClaim restitutedTo :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and item :: "'g"
  assumes "formerlyOwned person item"
    "\<not> currentClaim person item"
    "\<forall> p g. restitutedTo p g \<longrightarrow> currentClaim p g"
  shows "formerlyOwned person item \<and> \<not> restitutedTo person item"
  using assms by blast

lemma a_transient_wrong_can_leave_a_present_effect_to_which_restitution_can_be_addressed:
  fixes persistsAsEvent :: "'e \<Rightarrow> bool"
    and effectOf :: "'e \<Rightarrow> 'f"
    and persistsAsEffect repairable :: "'f \<Rightarrow> bool"
    and pastEvent :: "'e"
  assumes "\<not> persistsAsEvent pastEvent"
    "persistsAsEffect (effectOf pastEvent)"
    "\<forall> f. persistsAsEffect f \<longrightarrow> repairable f"
  shows "\<not> persistsAsEvent pastEvent \<and> repairable (effectOf pastEvent)"
  using assms by blast

lemma repairing_an_underallocation_uses_the_difference_between_the_due_share_and_the_share_received:
  fixes share received :: nat
  assumes "received \<le> share"
  shows "meets_due share (received + (share - received))"
  using assms by (rule restoring_the_shortfall_reestablishes_equality)

lemma if_salvation_required_literal_replacement_of_every_lost_good_an_irreplaceable_loss_would_make_the_condition_impossible:
  fixes literallyReplaceable requiredInKind :: "'l \<Rightarrow> bool"
    and loss :: "'l"
  assumes "\<not> literallyReplaceable loss"
    "\<forall> l. requiredInKind l \<longrightarrow> literallyReplaceable l"
  shows "\<not> requiredInKind loss"
  using assms by blast

lemma requiring_a_false_retraction_to_repair_even_true_information_would_conflict_with_the_obligation_of_truth:
  fixes repairsReputation lies permitted :: "'a \<Rightarrow> bool"
    and proposedRetraction :: "'a"
  assumes "\<forall> a. repairsReputation a \<longrightarrow> lies a"
    "\<forall> a. permitted a \<longrightarrow> \<not> lies a"
    "permitted proposedRetraction"
  shows "\<not> repairsReputation proposedRetraction"
  using assms by blast

lemma the_impossibility_of_erasing_past_insult_would_preclude_repair_if_repair_required_undoing_the_event:
  fixes canUndo canRepairHonor :: "'e \<Rightarrow> bool"
    and insult :: "'e"
  assumes "\<not> canUndo insult"
    "\<forall> e. canRepairHonor e \<longrightarrow> canUndo e"
  shows "\<not> canRepairHonor insult"
  using assms by blast

lemma a_prospective_benefice_can_be_obstructed_while_its_conferral_was_still_uncertain:
  fixes opportunity paysOut :: "'s \<Rightarrow> bool"
    and contingency :: "'s"
  assumes "opportunity contingency"
    "\<not> paysOut contingency"
  shows "\<not> (\<forall> s. opportunity s \<longrightarrow> paysOut s)"
  using assms by (rule an_uncertain_gain_need_not_have_the_value_of_actual_possession)

lemma augustines_condition_for_remission_applies_where_an_outstanding_unjust_deprivation_remains_unrepaired:
  fixes unrepaired remitted :: "'s \<Rightarrow> bool"
    and caseInPoint :: "'s"
  assumes "unrepaired caseInPoint"
    "\<forall> s. remitted s \<longrightarrow> \<not> unrepaired s"
  shows "\<not> remitted caseInPoint"
  using assms by blast

lemma the_absence_of_an_exact_equivalent_can_leave_a_feasible_alternative_reparation_available:
  fixes equivalent fitting feasible :: "'a \<Rightarrow> bool"
    and remedy :: "'a"
  assumes "\<forall> a. \<not> equivalent a"
    "fitting remedy \<and> feasible remedy"
  shows "\<exists> a. fitting a \<and> feasible a \<and> \<not> equivalent a"
  using assms by blast

datatype reputational_report = TrueAndJust | FalseAndUnjust | TrueButUnjust
datatype reputational_remedy = NoneOnThisGround | AcknowledgeFalsehood | AcknowledgeWrongfulDisclosure
fun remedy_for_report :: "reputational_report \<Rightarrow> reputational_remedy" where
  "remedy_for_report TrueAndJust = NoneOnThisGround"
| "remedy_for_report FalseAndUnjust = AcknowledgeFalsehood"
| "remedy_for_report TrueButUnjust = AcknowledgeWrongfulDisclosure"

lemma only_a_false_accusation_calls_for_retracting_untruth_while_unjust_true_speech_calls_for_truthful_repair:
  "remedy_for_report TrueButUnjust \<noteq> AcknowledgeFalsehood \<and>
   remedy_for_report TrueButUnjust \<noteq> NoneOnThisGround \<and>
   remedy_for_report FalseAndUnjust = AcknowledgeFalsehood"
  by simp

lemma a_later_expression_of_respect_can_repair_a_reputational_effect_without_erasing_the_original_insult:
  fixes pastInsultOccurred honorRepaired :: "'t \<Rightarrow> bool"
    and beforeRepair afterRepair :: "'t"
  assumes "pastInsultOccurred beforeRepair \<and> pastInsultOccurred afterRepair"
    "\<not> honorRepaired beforeRepair \<and> honorRepaired afterRepair"
  shows "pastInsultOccurred afterRepair \<and> honorRepaired afterRepair \<and> beforeRepair \<noteq> afterRepair"
  using assms by metis

lemma a_confirmed_appointment_and_an_unsettled_prospect_can_have_different_grounds_for_restitution:
  fixes confirmed equalRepair partialReparation :: "'c \<Rightarrow> bool"
    and settled prospective :: "'c"
  assumes "confirmed settled \<and> \<not> confirmed prospective"
    "\<forall> c. confirmed c \<longrightarrow> equalRepair c"
    "partialReparation prospective \<and> \<not> equalRepair prospective"
  shows "equalRepair settled \<and> partialReparation prospective \<and> \<not> equalRepair prospective"
  using assms by blast

end
