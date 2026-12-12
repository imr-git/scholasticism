theory Service_Speech_And_Restitution_After_An_Invalid_Grant_Disputed
  imports Free_Service_Attached_Goods_And_The_Titles_Of_Transfer_Disputed
begin

lemma gregorys_commendation_of_service_to_the_church_only_implies_a_purchase_if_service_is_the_consideration:
  fixes served consideredWorthy paidPrice :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "served minister"
    "\<forall> p. served p \<longrightarrow> consideredWorthy p"
    "\<forall> p. consideredWorthy p \<longrightarrow> paidPrice p"
  shows "paidPrice minister"
  using assms by blast

lemma kinship_and_rendered_service_can_supply_different_kinds_of_motive_for_a_grant:
  fixes favorsKin exchangesBenefit :: "'a \<Rightarrow> bool"
    and kinGrant :: "'a"
  assumes "favorsKin kinGrant"
    "\<not> exchangesBenefit kinGrant"
  shows "\<not> (\<forall> a. favorsKin a \<longrightarrow> exchangesBenefit a)"
  using assms by blast

lemma the_objection_moves_from_a_request_to_a_gratuitous_grant_by_assuming_no_favor_is_being_bought:
  fixes onRequest gratuitous exchanged :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. onRequest a \<longrightarrow> gratuitous a"
    "\<forall> a. gratuitous a \<longrightarrow> \<not> exchanged a"
  shows "\<forall> a. onRequest a \<longrightarrow> \<not> exchanged a"
  using assms by blast

lemma seeking_human_praise_is_not_alone_sufficient_for_a_sale_of_something_spiritual:
  fixes seeksPraise sellsSpiritual :: "'p \<Rightarrow> bool"
    and hypocrite :: "'p"
  assumes "seeksPraise hypocrite"
    "\<not> sellsSpiritual hypocrite"
  shows "\<not> (\<forall> p. seeksPraise p \<longrightarrow> sellsSpiritual p)"
  using assms by blast

lemma urban_counts_service_speech_and_money_when_the_grant_is_made_for_private_gain:
  fixes privateGain giftOfSpeech giftOfService cash simony :: "'t \<Rightarrow> bool"
    and transaction :: "'t"
  assumes "privateGain transaction"
    "giftOfService transaction"
    "\<forall> t. privateGain t \<longrightarrow> (giftOfSpeech t \<or> giftOfService t \<or> cash t) \<longrightarrow> simony t"
  shows "simony transaction"
  using assms by blast

lemma work_done_for_the_church_can_establish_worthiness_without_being_a_service_traded_for_office:
  fixes evidenceOfWorth tradedForOffice :: "'a \<Rightarrow> bool"
    and devotedWork :: "'a"
  assumes "evidenceOfWorth devotedWork"
    "\<not> tradedForOffice devotedWork"
  shows "\<not> (\<forall> a. evidenceOfWorth a \<longrightarrow> tradedForOffice a)"
  using assms by blast

lemma a_gratuitous_grant_motivated_by_kinship_and_a_bargain_to_provide_for_relatives_have_different_conditions:
  fixes favorsKin exchanged :: "'a \<Rightarrow> bool"
    and favor bargain :: "'a"
  assumes "favorsKin favor"
    "\<not> exchanged favor"
    "exchanged bargain"
  shows "(\<exists> a. favorsKin a \<and> \<not> exchanged a) \<and> exchanged bargain"
  using assms by blast

lemma the_candidates_worthiness_does_not_by_itself_establish_the_grantors_intention:
  fixes worthyRecipient seeksFavor :: "'a \<Rightarrow> bool"
    and grant :: "'a"
  assumes "worthyRecipient grant"
    "seeksFavor grant"
  shows "\<not> (\<forall> a. worthyRecipient a \<longrightarrow> \<not> seeksFavor a)"
  using assms by blast

lemma displaying_a_spiritual_work_for_praise_does_not_supply_the_transfer_required_for_a_sale:
  fixes display transfersSpiritual sellsSpiritual :: "'a \<Rightarrow> bool"
    and ostentation :: "'a"
  assumes "display ostentation"
    "\<not> transfersSpiritual ostentation"
    "\<forall> a. sellsSpiritual a \<longrightarrow> transfersSpiritual a"
  shows "display ostentation \<and> \<not> sellsSpiritual ostentation"
  using assms by blast

lemma an_indelible_sacramental_character_tests_an_unqualified_claim_that_every_effect_of_a_wrongful_acquisition_is_lost:
  fixes received lost :: "'g \<Rightarrow> bool"
    and character :: "'g"
  assumes "received character"
    "\<not> lost character"
  shows "\<not> (\<forall> g. received g \<longrightarrow> lost g)"
  using assms by blast

lemma the_argument_from_episcopal_command_requires_an_obligation_to_receive_orders_in_the_case_in_question:
  fixes issuesCommand binds mayConfer :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "issuesCommand bishop"
    "\<forall> p. issuesCommand p \<longrightarrow> binds p"
    "\<forall> p. binds p \<longrightarrow> mayConfer p"
  shows "mayConfer bishop"
  using assms by blast

lemma another_persons_action_without_the_recipients_consent_excludes_guilt_on_the_voluntariness_premise:
  fixes voluntary personallyGuilty :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> voluntary recipient"
    "\<forall> p. personallyGuilty p \<longrightarrow> voluntary p"
  shows "\<not> personallyGuilty recipient"
  using assms by blast

lemma restitution_to_every_recipient_would_be_unjustified_if_one_possible_recipient_would_profit_from_its_own_wrong:
  fixes profitsFromOwnWrong properRecipient :: "'p \<Rightarrow> bool"
    and accomplice :: "'p"
  assumes "profitsFromOwnWrong accomplice"
    "\<forall> p. properRecipient p \<longrightarrow> \<not> profitsFromOwnWrong p"
  shows "\<not> properRecipient accomplice"
  using assms by blast

lemma continued_vow_obligation_preserves_a_specific_placement_only_if_the_vow_entails_that_placement:
  fixes vowBinds retainsPlacement :: "'p \<Rightarrow> bool"
    and professed :: "'p"
  assumes "vowBinds professed"
    "\<forall> p. vowBinds p \<longrightarrow> retainsPlacement p"
  shows "retainsPlacement professed"
  using assms by blast

lemma an_interior_intent_can_meet_a_moral_description_without_meeting_the_conditions_for_external_penalty:
  fixes faultInWill outwardGround :: "'a \<Rightarrow> bool"
    and intention :: "'a"
  assumes "faultInWill intention"
    "\<not> outwardGround intention"
  shows "\<not> (\<forall> a. faultInWill a \<longrightarrow> outwardGround a)"
  using assms by blast

lemma a_case_of_dispensation_tests_an_absolute_rule_of_deprivation:
  fixes dispensedForPromotion mayRetain :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "dispensedForPromotion person"
    "\<forall> p. dispensedForPromotion p \<longrightarrow> mayRetain p"
  shows "\<not> (\<forall> p. \<not> mayRetain p)"
  using assms by blast

lemma the_cited_canon_denies_a_title_to_the_dignity_acquired_in_a_priced_promotion:
  fixes bought holdsGoodTitle :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and recipient :: "'p"
    and dignity :: "'g"
  assumes "bought recipient dignity"
    "\<forall> p g. bought p g \<longrightarrow> \<not> holdsGoodTitle p g"
  shows "\<not> holdsGoodTitle recipient dignity"
  using assms by blast

lemma the_character_of_orders_can_remain_while_lawful_exercise_and_grace_are_absent:
  fixes character grace lawfulExercise :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "character recipient"
    "\<not> grace recipient"
    "\<not> lawfulExercise recipient"
  shows "(\<not> (\<forall> p. character p \<longrightarrow> grace p)) \<and> \<not> (\<forall> p. character p \<longrightarrow> lawfulExercise p)"
  using assms by blast

lemma a_command_cannot_bind_someone_to_cooperate_in_an_unlawful_act_of_ordination:
  fixes knowinglyCooperates bindingCommand :: "'a \<Rightarrow> bool"
    and reception :: "'a"
  assumes "knowinglyCooperates reception"
    "\<forall> a. bindingCommand a \<longrightarrow> \<not> knowinglyCooperates a"
  shows "\<not> bindingCommand reception"
  using assms by blast

lemma a_defective_title_can_explain_the_loss_of_an_acquisition_even_where_the_recipient_is_personally_innocent:
  fixes personallyInnocent lacksTitle :: "'p \<Rightarrow> bool"
    and goodFaithRecipient :: "'p"
  assumes "personallyInnocent goodFaithRecipient"
    "lacksTitle goodFaithRecipient"
  shows "\<not> (\<forall> p. personallyInnocent p \<longrightarrow> \<not> lacksTitle p)"
  using assms by blast

lemma the_fault_of_a_prelate_need_not_be_imputed_to_every_member_of_the_injured_church:
  fixes memberOfChurch complicit :: "'p \<Rightarrow> bool"
    and innocentMember :: "'p"
  assumes "memberOfChurch innocentMember"
    "\<not> complicit innocentMember"
  shows "\<not> (\<forall> p. memberOfChurch p \<longrightarrow> complicit p)"
  using assms by blast

lemma resignation_of_a_defective_admission_and_a_fresh_admission_are_distinct_acts:
  fixes validTitle :: "'a \<Rightarrow> bool"
    and original renewed :: "'a"
  assumes "\<not> validTitle original"
    "validTitle renewed"
  shows "original \<noteq> renewed"
  using assms by blast

lemma an_intention_that_requires_repentance_need_not_incur_the_external_penalty_of_resignation:
  fixes repentanceDue resignationDue :: "'a \<Rightarrow> bool"
    and mentalIntention :: "'a"
  assumes "repentanceDue mentalIntention"
    "\<not> resignationDue mentalIntention"
  shows "\<not> (\<forall> a. repentanceDue a \<longrightarrow> resignationDue a)"
  using assms by blast

lemma a_dispensation_to_exercise_orders_in_the_same_church_need_not_confer_prelacy:
  fixes mayExerciseHigherOrders mayTakePrelacy :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "mayExerciseHigherOrders recipient"
    "\<not> mayTakePrelacy recipient"
  shows "\<not> (\<forall> p. mayExerciseHigherOrders p \<longrightarrow> mayTakePrelacy p)"
  using assms by blast

end
