theory Restitution_Judicial_Penalty_And_Prospective_Gain_Disputed
  imports Restitution_Possession_And_Repair_Of_Reputation_Disputed Moral_Judicial_Law
begin

lemma taking_the_multiple_in_exodus_as_the_amount_of_restitution_would_make_it_exceed_the_amount_originally_lost:
  fixes loss :: "'a \<Rightarrow> nat"
    and caseInPoint :: "'a"
  assumes "0 < loss caseInPoint"
  shows "loss caseInPoint < 4 * loss caseInPoint"
  using assms by arith

lemma taking_zacchaeuss_fourfold_offer_as_a_universal_obligation_requires_more_than_its_scriptural_record:
  fixes recordedExample obligatory :: "'a \<Rightarrow> bool"
    and fourfoldOffer :: "'a"
  assumes "recordedExample fourfoldOffer"
    "\<forall> a. recordedExample a \<longrightarrow> obligatory a"
  shows "obligatory fourfoldOffer"
  using assms by blast

lemma a_rightly_imposed_penalty_establishes_a_debt_after_sentence_under_the_objectors_principle:
  fixes adjudgedPayable owedAfterJudgment :: "'a \<Rightarrow> bool"
    and additionalSum :: "'a"
  assumes "adjudgedPayable additionalSum"
    "\<forall> a. adjudgedPayable a \<longrightarrow> owedAfterJudgment a"
  shows "owedAfterJudgment additionalSum"
  using assms by blast

lemma the_payment_that_restores_a_fixed_shortfall_is_exactly_the_amount_lost:
  fixes owed held payment :: nat
  assumes "held \<le> owed" "meets_due owed (held + payment)"
  shows "payment = owed - held"
  using assms by (rule repair_of_a_fixed_shortfall_determines_the_restitution_before_any_penalty)

lemma reenactment_can_supply_a_new_legal_ground_for_a_penal_determination_with_mosaic_precedent:
  fixes currentlyMosaic newlyEnacted currentlyBinding :: "'p \<Rightarrow> bool"
    and precept :: "'p"
  assumes "\<not> currentlyMosaic precept"
    "newlyEnacted precept"
    "\<forall> p. newlyEnacted p \<longrightarrow> currentlyBinding p"
  shows "currentlyBinding precept \<and> \<not> currentlyMosaic precept"
  using assms by (rule particular_judicial_content_can_be_reenacted_under_new_authority)

lemma a_voluntary_fourfold_offer_can_include_a_gratuitous_surplus_above_restoration_of_one_loss:
  fixes loss :: "'a \<Rightarrow> nat"
    and instanceGiven :: "'a"
  assumes "0 < loss instanceGiven"
  shows "4 * loss instanceGiven - loss instanceGiven = 3 * loss instanceGiven \<and> 0 < 3 * loss instanceGiven"
  using assms by arith

lemma a_penalty_can_be_due_after_judgment_without_having_been_owed_before_it:
  fixes owesPenalty :: "'t \<Rightarrow> bool"
    and beforeSentence afterSentence :: "'t"
  assumes "\<not> owesPenalty beforeSentence"
    "owesPenalty afterSentence"
  shows "owesPenalty afterSentence \<and> beforeSentence \<noteq> afterSentence"
  using assms by metis

lemma counting_the_entire_future_crop_as_already_lost_requires_an_inference_from_seed_to_an_assured_harvest:
  fixes sown assuredHarvest countsAsPresentLoss :: "'c \<Rightarrow> bool"
    and field :: "'c"
  assumes "sown field"
    "\<forall> c. sown c \<longrightarrow> assuredHarvest c"
    "\<forall> c. assuredHarvest c \<longrightarrow> countsAsPresentLoss c"
  shows "countsAsPresentLoss field"
  using assms by blast

lemma detaining_payment_and_the_loss_of_every_possible_profit_are_connected_only_if_the_relevant_gain_would_have_occurred:
  fixes possibleGain assuredGain compensableAsActual :: "'c \<Rightarrow> bool"
    and investment :: "'c"
  assumes "possibleGain investment"
    "\<forall> c. possibleGain c \<longrightarrow> assuredGain c"
    "\<forall> c. assuredGain c \<longrightarrow> compensableAsActual c"
  shows "compensableAsActual investment"
  using assms by blast

lemma the_objection_from_the_talents_transfers_a_reading_of_the_masters_speech_to_the_measure_of_human_restitution:
  fixes attributedToDivineJustice humanRule :: "'r \<Rightarrow> bool"
    and largerReturn :: "'r"
  assumes "attributedToDivineJustice largerReturn"
    "\<forall> r. attributedToDivineJustice r \<longrightarrow> humanRule r"
  shows "humanRule largerReturn"
  using assms by blast

lemma paying_for_an_unreceived_sum_as_well_as_the_whole_actual_loss_would_exceed_the_reparative_measure:
  fixes actualLoss additional :: "'a \<Rightarrow> nat"
    and caseInPoint :: "'a"
  assumes "0 < additional caseInPoint"
  shows "actualLoss caseInPoint < actualLoss caseInPoint + additional caseInPoint"
  using assms by arith

lemma a_sown_field_and_money_available_for_investment_can_each_fail_to_produce_their_expected_return:
  fixes prospect realized :: "'s \<Rightarrow> bool"
    and crop investment :: "'s"
  assumes "prospect crop \<and> \<not> realized crop"
    "prospect investment \<and> \<not> realized investment"
  shows "(prospect crop \<and> prospect investment) \<and> \<not> (\<forall> s. prospect s \<longrightarrow> realized s)"
proof
  show "prospect crop \<and> prospect investment" using assms by blast
  from assms(2) have p: "prospect investment" and f: "\<not> realized investment" by auto
  show "\<not> (\<forall>s. prospect s \<longrightarrow> realized s)" using p f
    by (rule an_uncertain_gain_need_not_have_the_value_of_actual_possession)
qed

lemma a_fruit_of_a_gift_can_require_the_recipients_activity_while_presupposing_a_gift_the_recipient_did_not_originate:
  fixes divineGift :: "'g \<Rightarrow> bool"
    and fruitOf :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and humanParticipation :: "'f \<Rightarrow> bool"
    and gift :: "'g"
    and outcome :: "'f"
  assumes "divineGift gift"
    "fruitOf outcome gift"
    "humanParticipation outcome"
  shows "\<exists> g f. divineGift g \<and> fruitOf f g \<and> humanParticipation f"
  using assms by blast

end
