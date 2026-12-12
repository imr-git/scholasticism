theory The_Power_To_Pardon_And_The_Change_Of_Will
  imports Lombard_Counting_Faults_And_Final_Impenitence_Arguments Refusal_And_Remedy_Disputed Moral_Essence_Of_Grace Aquinas_TertiaRemission Divine_Motion_And_Two_Orders_Of_Priority_In_Conversion
begin

lemma the_tears_of_esau_and_the_prayer_of_antiochus_would_be_counterexamples_if_either_outward_response_sufficed_for_true_repentance:
  fixes esau antiochus :: "'p"
    and weeps prays genuine pardoned :: "'p \<Rightarrow> bool"
  assumes "weeps esau \<and> prays antiochus"
    "\<not> pardoned esau \<and> \<not> pardoned antiochus"
    "\<forall> p. weeps p \<or> prays p \<longrightarrow> genuine p"
  shows "(genuine esau \<and> genuine antiochus) \<and> \<not> (\<forall> p. genuine p \<longrightarrow> pardoned p)"
  using assms by blast

lemma esaus_continued_hostility_and_antiochuss_distress_at_illness_distinguish_their_responses_from_repentance_for_offense_against_god:
  fixes esau antiochus :: "'p"
    and weeps prays keepsHostility regretsOnlyPain truePenance :: "'p \<Rightarrow> bool"
  assumes "weeps esau \<and> prays antiochus"
    "keepsHostility esau \<and> regretsOnlyPain antiochus"
    "\<forall> p. truePenance p \<longrightarrow> \<not> keepsHostility p \<and> \<not> regretsOnlyPain p"
  shows "(weeps esau \<and> \<not> truePenance esau) \<and> (prays antiochus \<and> \<not> truePenance antiochus)"
  using assms by blast

lemma an_absolute_inability_to_humble_oneself_would_block_pardon_through_penitence_even_if_the_fault_were_consciously_acknowledged:
  fixes envious :: "'p"
    and knows canHumble canRepent :: "'p \<Rightarrow> bool"
  assumes "knows envious"
    "\<not> canHumble envious"
    "\<forall> p. canRepent p \<longrightarrow> canHumble p"
  shows "(knows envious \<and> \<not> canRepent envious) \<and> \<not> (\<forall> p. knows p \<longrightarrow> canRepent p)"
  using assms by blast

lemma an_exceptional_conversion_refutes_the_claim_that_a_difficult_to_heal_offense_cannot_be_healed_at_all:
  fixes convert :: "'p"
    and obstinate turned pardoned broadSense difficult :: "'p \<Rightarrow> bool"
  assumes "obstinate convert"
    "turned convert"
    "\<forall> p. obstinate p \<longrightarrow> broadSense p"
    "\<forall> p. turned p \<longrightarrow> pardoned p"
    "\<forall> p. broadSense p \<longrightarrow> difficult p"
  shows "(\<exists> p. difficult p \<and> pardoned p) \<and> \<not> (\<forall> p. difficult p \<longrightarrow> \<not> pardoned p)"
proof -
  have h: "\<exists>p. broadSense p \<and> pardoned p" by (rule a_converted_obstinate_person_disproves_universal_irremissibility_in_the_broad_sense[where convert=convert and obstinate=obstinate and converted=turned and remitted=pardoned and broadSense=broadSense, OF assms(1-4)])
  from h assms(5) show ?thesis by blast
qed

lemma matthews_denial_of_pardon_in_both_ages_would_exclude_remission_if_the_offense_were_identified_without_further_qualification:
  fixes offense :: "'f"
    and forgivenNow forgivenLater remissible :: "'f \<Rightarrow> bool"
  assumes "\<not> forgivenNow offense \<and> \<not> forgivenLater offense"
    "\<forall> f. remissible f \<longrightarrow> forgivenNow f \<or> forgivenLater f"
  shows "\<not> remissible offense"
  using assms by blast

lemma the_final_refusal_of_penance_and_the_loss_of_an_ordinary_remedy_in_a_living_person_do_not_have_the_same_extension:
  fixes living finalCase :: "'p"
    and ordinary available healed finalRefusal :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. ordinary p \<longrightarrow> available p"
    "\<not> available living"
    "healed living"
    "finalRefusal finalCase"
    "\<forall> p. finalRefusal p \<longrightarrow> \<not> healed p"
  shows "(\<not> ordinary living \<and> healed living) \<and> \<not> healed finalCase"
proof -
  have h: "\<not> ordinary living \<and> healed living" by (rule a_case_of_divine_healing_can_coexist_with_the_loss_of_an_ordinary_remedy[where ordinaryReturn=ordinary and remedyAvailable=available and healedByGod=healed and person=living, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma ezekiels_promise_concerns_all_the_offenses_of_the_person_who_turns:
  fixes person :: "'p"
    and fault :: "'f"
    and turns :: "'p \<Rightarrow> bool"
    and committed heldAgainst :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "turns person"
    "committed person fault"
    "\<forall> p f. turns p \<longrightarrow> committed p f \<longrightarrow> \<not> heldAgainst p f"
  shows "\<not> heldAgainst person fault"
  using assms by blast

lemma a_wayfarers_fault_is_remissible_when_neither_the_capacity_for_conversion_nor_the_efficacy_of_the_passion_is_exhausted:
  fixes fault fixedCase :: "'f"
    and wayfarer canRepent efficacy remissible :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. wayfarer f \<longrightarrow> canRepent f"
    "\<forall> f. wayfarer f \<longrightarrow> efficacy f"
    "\<forall> f. \<not> remissible f \<longrightarrow> \<not> canRepent f \<or> \<not> efficacy f"
    "wayfarer fault"
    "\<not> canRepent fixedCase"
  shows "(remissible fault \<and> canRepent fault) \<and> \<not> wayfarer fixedCase"
proof -
  have h: "\<forall>x. wayfarer x \<longrightarrow> remissible x" by (rule remissibility_follows_from_the_possibility_of_repentance_and_the_sufficiency_of_the_passion[where faultOfWayfarer=wayfarer and canRepent=canRepent and efficacySuffices=efficacy and remissible=remissible, OF assms(1-3)])
  from h assms(1,4,5) show ?thesis by blast
qed

lemma a_transfer_from_infant_to_adult_would_follow_if_equal_divine_power_implied_identical_recipient_conditions:
  fixes infant adult :: "'p"
    and pardoned repents :: "'p \<Rightarrow> bool"
  assumes "pardoned infant \<and> \<not> repents infant"
    "pardoned infant \<longrightarrow> \<not> repents infant \<longrightarrow> pardoned adult \<and> \<not> repents adult"
  shows "\<not> (\<forall> p. pardoned p \<longrightarrow> repents p) \<and> (pardoned adult \<and> \<not> repents adult)"
  using assms by blast

lemma habitual_disorder_in_the_infant_and_actual_voluntary_disorder_in_the_adult_require_distinct_modes_of_change:
  fixes infant adult :: "'p"
    and inheritedOnly actualFault pardoned habitualChange actualChange :: "'p \<Rightarrow> bool"
  assumes "inheritedOnly infant \<and> pardoned infant \<and> \<not> actualChange infant"
    "actualFault adult \<and> pardoned adult"
    "\<forall> p. inheritedOnly p \<longrightarrow> pardoned p \<longrightarrow> habitualChange p"
    "\<forall> p. actualFault p \<longrightarrow> pardoned p \<longrightarrow> actualChange p"
  shows "(habitualChange infant \<and> \<not> actualChange infant) \<and> actualChange adult"
  using assms by blast

lemma freedom_from_external_sacramental_means_would_exclude_interior_repentance_only_by_identifying_it_with_external_administration:
  fixes penitent :: "'p"
    and remitted receivesRite repents :: "'p \<Rightarrow> bool"
  assumes "remitted penitent \<and> \<not> receivesRite penitent"
    "\<forall> p. repents p \<longrightarrow> receivesRite p"
  shows "remitted penitent \<and> \<not> repents penitent"
  using assms by blast

lemma dispensing_with_the_exterior_rite_does_not_prevent_a_graced_interior_conversion_in_the_gospel_case:
  fixes woman :: "'p"
    and forgiven received moved repents :: "'p \<Rightarrow> bool"
  assumes "forgiven woman"
    "\<not> received woman"
    "moved woman"
    "\<forall> p. moved p \<longrightarrow> repents p"
  shows "(repents woman \<and> \<not> received woman) \<and> \<not> (\<forall> p. forgiven p \<longrightarrow> received p)"
  by (rule the_exterior_rite_can_be_absent_in_christs_exceptional_pardon_while_an_interior_act_of_repentance_is_present[where woman=woman and forgiven=forgiven and receivedExterior=received and movedByGrace=moved and repents=repents, OF assms(1-4)])

lemma the_human_capacity_to_pardon_an_unrepentant_enemy_supports_the_objection_only_if_greater_mercy_preserves_the_same_lack_of_effect_on_the_other_will:
  fixes enemy :: "'p"
    and pardonedByPerson turns pardonedByGod :: "'p \<Rightarrow> bool"
  assumes "pardonedByPerson enemy \<and> \<not> turns enemy"
    "\<forall> p. pardonedByPerson p \<longrightarrow> \<not> turns p \<longrightarrow> pardonedByGod p"
  shows "pardonedByGod enemy \<and> \<not> turns enemy"
  using assms by blast

lemma the_power_to_move_the_other_will_to_repentance_is_the_comparison_under_which_divine_mercy_exceeds_human_mercy:
  fixes god human :: "'a"
    and enemy :: "'p"
    and pardons movesToRepent :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "pardons human enemy \<and> \<not> movesToRepent human enemy"
    "pardons god enemy"
    "\<forall> p. pardons god p \<longrightarrow> movesToRepent god p"
  shows "(movesToRepent god enemy \<and> \<not> movesToRepent human enemy) \<and> \<not> (\<forall> a p. pardons a p \<longrightarrow> movesToRepent a p)"
  using assms by blast

lemma the_promise_of_withdrawing_judgment_if_a_nation_repents_does_not_by_its_conditional_form_alone_establish_the_converse:
  fixes people :: "'p"
    and turns relieved :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. turns p \<longrightarrow> relieved p"
    "relieved people \<and> \<not> turns people"
  shows "(\<forall> p. turns p \<longrightarrow> relieved p) \<and> \<not> (\<forall> p. relieved p \<longrightarrow> turns p)"
  using assms by blast

lemma the_causal_character_of_divine_favor_requires_an_interior_change_when_a_deliberate_aversion_is_forgiven:
  fixes person :: "'p"
    and speciallyLoved willsGood receivesGood turnsFromFault intendsAmendment :: "'p \<Rightarrow> bool"
  assumes "speciallyLoved person"
    "\<forall> p. speciallyLoved p \<longrightarrow> willsGood p"
    "\<forall> p. willsGood p \<longrightarrow> receivesGood p"
    "\<forall> p. receivesGood p \<longrightarrow> turnsFromFault p"
    "\<forall> p. turnsFromFault p \<longrightarrow> intendsAmendment p"
  shows "receivesGood person \<and> turnsFromFault person \<and> intendsAmendment person"
proof -
  have h: "receivesGood person" by (rule divine_love_produces_a_good_in_the_recipient[where speciallyLoved=speciallyLoved and willsEternalGood=willsGood and receivesSupernaturalGood=receivesGood and a=person, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

end
