theory Formation_The_Claims_Of_Parents_And_The_Duration_Of_Pastoral_Care_Disputed
  imports Lombard_Decalogue_And_Veracity_Arguments The_Beginner_The_Promise_Of_Entry_And_The_Time_For_Trial_Disputed
begin

lemma a_historical_canonical_age_for_profession_is_not_an_age_for_every_kind_of_reception_into_a_community:
  fixes welcomed eligible professed :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "welcomed child"
    "\<not> eligible child"
    "\<forall> p. professed p \<longrightarrow> eligible p"
  shows "\<exists> p. welcomed p \<and> \<not> professed p"
  by (rule receiving_upbringing_in_a_community_and_being_capable_of_solemn_profession_differ[where receivedForUpbringing=welcomed and eligibleToProfess=eligible and solemnlyProfessed=professed and child=child, OF assms])

lemma eligibility_for_upbringing_can_precede_eligibility_for_a_solemn_profession_under_the_cited_rules:
  fixes welcomed eligible professed :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "welcomed child"
    "\<not> eligible child"
    "\<forall> p. professed p \<longrightarrow> eligible p"
  shows "\<exists> p. welcomed p \<and> \<not> professed p"
  by (rule a_historical_canonical_age_for_profession_is_not_an_age_for_every_kind_of_reception_into_a_community[where welcomed=welcomed and eligible=eligible and professed=professed and child=child, OF assms])

lemma the_secondary_penitential_use_of_a_discipline_does_not_make_an_earlier_fault_a_condition_of_learning_from_it:
  fixes teachable previouslyAtFault benefits :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "teachable child"
    "\<not> previouslyAtFault child"
    "\<forall> p. teachable p \<longrightarrow> benefits p"
  shows "benefits child \<and> \<not> (\<forall> p. benefits p \<longrightarrow> previouslyAtFault p)"
  using assms by blast

lemma the_capacity_to_be_formed_can_supply_a_reason_for_upbringing_apart_from_the_secondary_use_of_penance:
  fixes teachable previouslyAtFault benefits :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "teachable child"
    "\<not> previouslyAtFault child"
    "\<forall> p. teachable p \<longrightarrow> benefits p"
  shows "benefits child \<and> \<not> (\<forall> p. benefits p \<longrightarrow> previouslyAtFault p)"
  by (rule the_secondary_penitential_use_of_a_discipline_does_not_make_an_earlier_fault_a_condition_of_learning_from_it[where teachable=teachable and previouslyAtFault=previouslyAtFault and benefits=benefits and child=child, OF assms])

lemma a_canon_against_compelling_an_oath_does_not_identify_moral_deliberation_with_enforceability_in_an_ecclesiastical_forum:
  fixes deliberate freePromise recognizedInForum boundInConscience :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "deliberate person \<and> freePromise person"
    "\<not> recognizedInForum person"
    "\<forall> p. deliberate p \<longrightarrow> freePromise p \<longrightarrow> boundInConscience p"
  shows "boundInConscience person \<and> \<not> recognizedInForum person"
  using assms by blast

lemma aquinas_distinguishes_a_freely_deliberated_simple_promise_in_conscience_from_its_historical_legal_effect:
  fixes deliberate freePromise recognizedInForum boundInConscience :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "deliberate person \<and> freePromise person"
    "\<not> recognizedInForum person"
    "\<forall> p. deliberate p \<longrightarrow> freePromise p \<longrightarrow> boundInConscience p"
  shows "boundInConscience person \<and> \<not> recognizedInForum person"
  by (rule a_canon_against_compelling_an_oath_does_not_identify_moral_deliberation_with_enforceability_in_an_ecclesiastical_forum[where deliberate=deliberate and freePromise=freePromise and recognizedInForum=recognizedInForum and boundInConscience=boundInConscience and person=person, OF assms])

lemma the_power_to_revoke_under_numbers_thirty_does_not_by_itself_imply_that_the_original_undertaking_was_wrong:
  fixes mayMake revocable wrongful :: "'v \<Rightarrow> bool"
    and vow :: "'v"
  assumes "mayMake vow \<and> revocable vow"
    "\<forall> v. mayMake v \<longrightarrow> \<not> wrongful v"
  shows "revocable vow \<and> \<not> (\<forall> v. revocable v \<longrightarrow> wrongful v)"
  using assms by blast

lemma a_revocable_promise_can_be_within_the_promisers_limited_capacity_without_prejudicing_the_authority_to_revoke:
  fixes mayMake revocable wrongful :: "'v \<Rightarrow> bool"
    and vow :: "'v"
  assumes "mayMake vow \<and> revocable vow"
    "\<forall> v. mayMake v \<longrightarrow> \<not> wrongful v"
  shows "revocable vow \<and> \<not> (\<forall> v. revocable v \<longrightarrow> wrongful v)"
  by (rule the_power_to_revoke_under_numbers_thirty_does_not_by_itself_imply_that_the_original_undertaking_was_wrong[where mayMake=mayMake and revocable=revocable and wrongful=wrongful and vow=vow, OF assms])

lemma origens_reading_of_let_the_children_come_supports_receiving_a_child_for_the_childs_benefit:
  fixes young beneficialReception mayReceive :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "young child"
    "beneficialReception child"
    "\<forall> p. young p \<longrightarrow> beneficialReception p \<longrightarrow> mayReceive p"
  shows "young child \<and> mayReceive child"
  using assms by blast

lemma where_necessary_aid_is_owed_the_reverence_of_the_entrant_alone_does_not_fulfill_the_command_to_honor_parents:
  fixes respectful helper :: "'p"
    and reveres supplies honors :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. honors p \<longleftrightarrow> reveres p \<and> supplies p"
    "reveres respectful"
    "\<not> supplies respectful"
    "supplies helper"
    "\<not> reveres helper"
  shows "(\<not> honors respectful \<and> \<not> honors helper) \<and> \<not> (\<forall> p. reveres p \<longrightarrow> honors p) \<and> \<not> (\<forall> p. supplies p \<longrightarrow> honors p)"
  by (rule honor_of_parents_requires_both_due_reverence_and_provision_of_necessities[where courteous=respectful and provider=helper and reverence=reveres and supplies=supplies and honors=honors, OF assms])

lemma honor_can_be_preserved_by_appropriate_aid_and_reverence_in_a_new_state_while_anothers_unprovided_need_remains_a_real_limit:
  fixes applicant respectful helper :: "'p"
    and reveres supplies honors :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. honors p \<longleftrightarrow> reveres p \<and> supplies p"
    "reveres respectful"
    "\<not> supplies respectful"
    "supplies helper"
    "\<not> reveres helper"
    "reveres applicant \<and> supplies applicant"
  shows "honors applicant \<and> \<not> honors respectful \<and> \<not> honors helper"
proof -
  have full: "(\<not> honors respectful \<and> \<not> honors helper) \<and> \<not> (\<forall>p. reveres p \<longrightarrow> honors p) \<and> \<not> (\<forall>p. supplies p \<longrightarrow> honors p)"
    by (rule where_necessary_aid_is_owed_the_reverence_of_the_entrant_alone_does_not_fulfill_the_command_to_honor_parents[where respectful=respectful and helper=helper and reveres=reveres and supplies=supplies and honors=honors, OF assms(1-5)])
  have admitted: "honors applicant" using assms(1,6) by blast
  from admitted full show ?thesis by blast
qed

lemma the_historical_analogy_with_servitude_requires_a_rule_transferring_the_power_to_dispose_of_a_person:
  fixes owesFilialDuty canChooseVocation :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "owesFilialDuty child"
    "canChooseVocation child"
  shows "owesFilialDuty child \<and> \<not> (\<forall> p. owesFilialDuty p \<longrightarrow> \<not> canChooseVocation p)"
  using assms by blast

lemma filiation_and_personal_choice_of_vocation_can_coexist_without_canceling_the_duty_of_aid:
  fixes owesFilialDuty canChooseVocation :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "owesFilialDuty child"
    "canChooseVocation child"
  shows "owesFilialDuty child \<and> \<not> (\<forall> p. owesFilialDuty p \<longrightarrow> \<not> canChooseVocation p)"
  by (rule the_historical_analogy_with_servitude_requires_a_rule_transferring_the_power_to_dispose_of_a_person[where owesFilialDuty=owesFilialDuty and canChooseVocation=canChooseVocation and child=child, OF assms])

lemma a_money_debt_can_bind_the_debtors_available_goods_without_giving_the_creditor_title_to_the_person:
  fixes owesMoney hasAvailableGoods mustYieldGoods personPledged :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "owesMoney debtor \<and> hasAvailableGoods debtor"
    "\<forall> p. owesMoney p \<longrightarrow> hasAvailableGoods p \<longrightarrow> mustYieldGoods p"
    "\<not> personPledged debtor"
  shows "mustYieldGoods debtor \<and> \<not> (\<forall> p. owesMoney p \<longrightarrow> personPledged p)"
  using assms by blast

lemma an_obligation_to_render_available_property_does_not_give_a_creditor_an_unlimited_claim_to_the_free_person:
  fixes owesMoney hasAvailableGoods mustYieldGoods personPledged :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "owesMoney debtor \<and> hasAvailableGoods debtor"
    "\<forall> p. owesMoney p \<longrightarrow> hasAvailableGoods p \<longrightarrow> mustYieldGoods p"
    "\<not> personPledged debtor"
  shows "mustYieldGoods debtor \<and> \<not> (\<forall> p. owesMoney p \<longrightarrow> personPledged p)"
  by (rule a_money_debt_can_bind_the_debtors_available_goods_without_giving_the_creditor_title_to_the_person[where owesMoney=owesMoney and hasAvailableGoods=hasAvailableGoods and mustYieldGoods=mustYieldGoods and personPledged=personPledged and debtor=debtor, OF assms])

lemma the_call_of_james_and_john_gives_a_case_of_leaving_the_parental_house_to_follow:
  fixes leavesHouse follows boundToRemainByCustom :: "'p \<Rightarrow> bool"
    and james :: "'p"
  assumes "leavesHouse james \<and> follows james"
    "\<forall> p. leavesHouse p \<longrightarrow> follows p \<longrightarrow> \<not> boundToRemainByCustom p"
  shows "follows james \<and> \<not> boundToRemainByCustom james"
  using assms by blast

lemma a_priest_can_owe_care_while_holding_a_parish_without_being_bound_to_hold_it_forever:
  fixes holds owesCare :: "'t \<Rightarrow> bool"
    and now later :: "'t"
  assumes "holds now"
    "\<not> holds later"
    "\<forall> t. holds t \<longrightarrow> owesCare t"
  shows "owesCare now \<and> \<not> (\<forall> t. holds t)"
  using assms by blast

lemma gregorys_surety_entails_a_duty_during_tenure_and_does_not_by_itself_impose_perpetuity_of_tenure:
  fixes holds owesCare :: "'t \<Rightarrow> bool"
    and now later :: "'t"
  assumes "holds now"
    "\<not> holds later"
    "\<forall> t. holds t \<longrightarrow> owesCare t"
  shows "owesCare now \<and> \<not> (\<forall> t. holds t)"
  by (rule a_priest_can_owe_care_while_holding_a_parish_without_being_bound_to_hold_it_forever[where holds=holds and owesCare=owesCare and now=now and later=later, OF assms])

lemma permission_for_one_cleric_to_seek_entry_does_not_imply_that_every_cleric_will_leave:
  fixes permitted leaves :: "'p \<Rightarrow> bool"
    and one remains :: "'p"
  assumes "\<forall> p. permitted p"
    "leaves one"
    "\<not> leaves remains"
  shows "(\<forall> p. permitted p) \<and> (\<exists> p. leaves p) \<and> \<not> (\<forall> p. leaves p)"
  using assms by blast

lemma jeromes_response_to_the_universal_departure_argument_distinguishes_distributed_permission_from_universal_exercise:
  fixes permitted leaves :: "'p \<Rightarrow> bool"
    and one remains :: "'p"
  assumes "\<forall> p. permitted p"
    "leaves one"
    "\<not> leaves remains"
  shows "(\<forall> p. permitted p) \<and> (\<exists> p. leaves p) \<and> \<not> (\<forall> p. leaves p)"
  by (rule permission_for_one_cleric_to_seek_entry_does_not_imply_that_every_cleric_will_leave[where permitted=permitted and leaves=leaves and one=one and remains=remains, OF assms])

lemma the_excellence_of_conveying_contemplated_truth_does_not_change_a_revocable_charge_into_a_perpetual_one:
  fixes ordained hasCharge permanentlyBound :: "'p \<Rightarrow> bool"
    and priest :: "'p"
  assumes "ordained priest"
    "hasCharge priest"
    "\<not> permanentlyBound priest"
  shows "\<not> (\<forall> p. ordained p \<longrightarrow> hasCharge p \<longrightarrow> permanentlyBound p)"
  by (rule the_possibility_of_leaving_a_revocable_cure_differs_from_a_perpetual_charge[where sacredOrder=ordained and holdsCharge=hasCharge and permanentlyBound=permanentlyBound and cleric=priest, OF assms])

lemma the_decree_on_the_cleric_under_a_bishop_provides_an_instance_of_authorized_entry_despite_local_objection:
  fixes covered locallyOpposed mayEnter :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "covered cleric"
    "locallyOpposed cleric"
    "\<forall> p. covered p \<longrightarrow> mayEnter p"
  shows "mayEnter cleric \<and> \<not> (\<forall> p. locallyOpposed p \<longrightarrow> \<not> mayEnter p)"
  using assms by blast

end
