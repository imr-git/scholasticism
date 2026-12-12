theory Fulfilled_Signs_And_The_Apostolic_Dispute_Over_Observance
  imports The_Practice_Before_Moses_And_The_Efficacy_Of_Rites_Under_The_Law
begin

lemma baruchs_description_of_an_everlasting_law_extends_to_each_ceremonial_form_only_if_every_part_inherits_the_wholes_duration:
  fixes law rite :: "'l"
    and everlasting :: "'l \<Rightarrow> bool"
    and partOf :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "everlasting law"
    "partOf rite law"
    "\<forall> x y. partOf x y \<longrightarrow> everlasting y \<longrightarrow> everlasting x"
  shows "everlasting rite"
  using assms by blast

lemma the_continuing_moral_obligation_and_the_continuing_truth_of_a_type_do_not_require_continued_observance_of_the_original_ritual_form:
  fixes norm rite :: "'p"
    and binds truthEndures :: "'p \<Rightarrow> bool"
  assumes "binds norm"
    "truthEndures rite"
    "\<not> binds rite"
  shows "(binds norm \<and> truthEndures rite \<and> \<not> binds rite) \<and> norm \<noteq> rite \<and> \<not> (\<forall> p. truthEndures p \<longrightarrow> binds p)"
  using assms by metis

lemma christs_instruction_to_the_healed_person_witnesses_observance_during_his_ministry_without_yet_locating_the_end_of_its_obligation:
  fixes encounter :: "'t"
    and ministry prescribed observed :: "'t \<Rightarrow> bool"
  assumes "ministry encounter \<and> prescribed encounter"
    "\<forall> t. prescribed t \<longrightarrow> observed t"
  shows "(\<exists> t. ministry t \<and> observed t) \<and> \<not> (\<forall> t. ministry t \<longrightarrow> \<not> prescribed t)"
  using assms by metis

lemma the_command_to_the_healed_person_and_the_torn_veil_are_separated_by_the_completion_of_redemption_at_the_passion:
  fixes healing passion :: "'t"
    and gospelBegun complete required :: "'t \<Rightarrow> bool"
  assumes "gospelBegun healing \<and> required healing"
    "\<not> complete healing \<and> complete passion"
    "\<forall> t. complete t \<longrightarrow> \<not> required t"
  shows "(gospelBegun healing \<and> required healing) \<and> \<not> required passion \<and> healing \<noteq> passion"
  using assms by metis

lemma the_persistence_of_a_literal_reason_would_preserve_the_obligation_if_that_reason_remained_sufficient_under_changed_conditions:
  fixes rite :: "'r"
    and literalReason stillBinds :: "'r \<Rightarrow> bool"
  assumes "literalReason rite"
    "\<forall> r. literalReason r \<longrightarrow> stillBinds r"
  shows "stillBinds rite"
  using assms by blast

lemma a_reason_for_worship_under_faith_in_one_still_to_come_can_cease_to_apply_in_that_form_when_he_has_come:
  fixes rite :: "'r"
    and expressesFuture fits remainsBinding :: "'r \<Rightarrow> bool"
  assumes "expressesFuture rite"
    "\<forall> r. fits r \<longrightarrow> \<not> expressesFuture r"
    "\<forall> r. remainsBinding r \<longrightarrow> fits r"
  shows "\<not> fits rite \<and> \<not> remainsBinding rite"
proof -
  note n = a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled[where professesStillFuture=expressesFuture and appropriateAfterFulfillment=fits and rite=rite, OF assms(1,2)]
  from n assms(3) show ?thesis by blast
qed

lemma the_enduring_duties_of_imitating_abraham_and_remembering_creation_preserve_the_old_signs_only_on_a_premise_about_unchanging_expression:
  fixes sign sabbath :: "'s"
    and faith creation :: "'e"
    and expresses :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
    and enduring :: "'e \<Rightarrow> bool"
    and stillRequired :: "'s \<Rightarrow> bool"
  assumes "expresses sign faith \<and> expresses sabbath creation"
    "enduring faith \<and> enduring creation"
    "\<forall> s e. expresses s e \<longrightarrow> enduring e \<longrightarrow> stillRequired s"
  shows "stillRequired sign \<and> stillRequired sabbath"
  using assms by blast

datatype christian_commemoration = LordsDay | MarianFeast | PassionAndResurrection | GiftOfSpirit | ApostlesFeast | MartyrsAndConfessors | DedicationFeast | AngelsFeast | AllSaintsFeast
fun corresponding_feasts :: "law_festival \<Rightarrow> christian_commemoration list" where
  "corresponding_feasts DailyGift = []"
| "corresponding_feasts WeeklySabbath = [LordsDay]"
| "corresponding_feasts NewMoon = [MarianFeast]"
| "corresponding_feasts PaschalFeast = [PassionAndResurrection]"
| "corresponding_feasts PentecostFeast = [GiftOfSpirit]"
| "corresponding_feasts TrumpetFeast = [ApostlesFeast]"
| "corresponding_feasts ExpiationFeast = [MartyrsAndConfessors]"
| "corresponding_feasts BoothsFeast = [DedicationFeast]"
| "corresponding_feasts EighthAssembly = [AngelsFeast, AllSaintsFeast]"

lemma the_seven_periodic_feasts_have_distinct_christian_correspondences_in_this_reading_while_aquinas_gives_two_successors_for_the_appended_assembly:
  "length periodic_list = 7 \<and> EighthAssembly \<notin> set periodic_list \<and>
   map corresponding_feasts periodic_list = [[LordsDay], [MarianFeast], [PassionAndResurrection], [GiftOfSpirit], [ApostlesFeast], [MartyrsAndConfessors], [DedicationFeast]] \<and>
   corresponding_feasts EighthAssembly = [AngelsFeast, AllSaintsFeast]"
proof (intro conjI)
  from the_seven_periodic_solemnities_counted_in_the_reply_have_one_weekly_one_monthly_and_five_yearly_members_apart_from_the_continual_offering_and_the_appended_assembly
    show "length periodic_list = 7" by blast
  from the_seven_periodic_solemnities_counted_in_the_reply_have_one_weekly_one_monthly_and_five_yearly_members_apart_from_the_continual_offering_and_the_appended_assembly
    show "EighthAssembly \<notin> set periodic_list" by blast
  show "map corresponding_feasts periodic_list = [[LordsDay], [MarianFeast], [PassionAndResurrection], [GiftOfSpirit], [ApostlesFeast], [MartyrsAndConfessors], [DedicationFeast]]" by (simp add: periodic_list_def)
  show "corresponding_feasts EighthAssembly = [AngelsFeast, AllSaintsFeast]" by simp
qed
lemma the_shadow_in_colossians_and_the_aging_covenant_in_hebrews_together_limit_judgment_by_food_and_festival:
  fixes sabbath :: "'r"
    and shadow belongsToOld noLongerCriterion :: "'r \<Rightarrow> bool"
  assumes "shadow sabbath"
    "belongsToOld sabbath"
    "\<forall> r. shadow r \<longrightarrow> belongsToOld r \<longrightarrow> noLongerCriterion r"
  shows "noLongerCriterion sabbath"
  using assms by blast

lemma the_christian_state_keeps_heavenly_glory_future_after_the_means_of_entry_are_accomplished_and_therefore_differs_from_both_neighboring_states:
  fixes law gospel glory :: "'t"
    and meansFuture goalFuture praise :: "'t \<Rightarrow> bool"
  assumes "meansFuture law \<and> goalFuture law"
    "\<not> meansFuture gospel \<and> goalFuture gospel"
    "\<not> meansFuture glory \<and> \<not> goalFuture glory \<and> praise glory"
  shows "(goalFuture gospel \<and> \<not> meansFuture gospel \<and> praise glory) \<and> law \<noteq> gospel \<and> gospel \<noteq> glory \<and> law \<noteq> glory"
  using assms by metis

lemma the_actions_of_paul_in_acts_sixteen_and_twenty_one_supply_a_counterexample_to_a_prohibition_admitting_no_postpassion_qualification:
  fixes timothy purification :: "'r"
    and postPassion apostolic gravelyWrong :: "'r \<Rightarrow> bool"
  assumes "(postPassion timothy \<and> apostolic timothy) \<and> (postPassion purification \<and> apostolic purification)"
    "\<forall> r. apostolic r \<longrightarrow> \<not> gravelyWrong r"
  shows "(\<exists> r. postPassion r \<and> \<not> gravelyWrong r) \<and> \<not> (\<forall> r. postPassion r \<longrightarrow> gravelyWrong r)"
  using assms by blast

lemma augustines_intermediate_period_allows_timothys_observance_without_imposing_the_sign_upon_titus_or_assuming_it_sufficient_for_salvation:
  fixes timothy titus :: "'p"
    and ancestralCommunity trustsSignNecessary mayObserve required :: "'p \<Rightarrow> bool"
  assumes "ancestralCommunity timothy \<and> \<not> trustsSignNecessary timothy"
    "\<not> ancestralCommunity titus"
    "\<forall> p. ancestralCommunity p \<longrightarrow> \<not> trustsSignNecessary p \<longrightarrow> mayObserve p"
    "\<forall> p. \<not> required p"
  shows "(mayObserve timothy \<and> \<not> required timothy \<and> \<not> required titus) \<and> timothy \<noteq> titus \<and> \<not> (\<forall> p. mayObserve p \<longrightarrow> required p)"
  using assms by metis

lemma peters_withdrawal_at_antioch_proves_unqualified_permission_only_if_his_action_in_this_case_was_above_reproof:
  fixes withdrawal :: "'a"
    and performedByPeter blameless :: "'a \<Rightarrow> bool"
  assumes "performedByPeter withdrawal"
    "\<forall> a. performedByPeter a \<longrightarrow> blameless a"
  shows "blameless withdrawal"
  using assms by blast

lemma the_truth_of_pauls_scriptural_rebuke_rules_out_a_purely_feigned_reproof_and_the_cause_for_blame_is_the_scandal_to_gentile_believers:
  fixes withdrawal observance :: "'a"
    and declaredBlameworthy reallyBlameworthy feignedRebuke causesScandal permitted :: "'a \<Rightarrow> bool"
  assumes "declaredBlameworthy withdrawal"
    "\<forall> a. declaredBlameworthy a \<longrightarrow> reallyBlameworthy a"
    "\<forall> a. feignedRebuke a \<longrightarrow> \<not> reallyBlameworthy a"
    "causesScandal withdrawal"
    "permitted observance"
    "\<forall> a. causesScandal a \<longrightarrow> \<not> permitted a"
  shows "(reallyBlameworthy withdrawal \<and> \<not> feignedRebuke withdrawal) \<and> (permitted observance \<and> \<not> permitted withdrawal) \<and> observance \<noteq> withdrawal"
  using assms by metis

lemma the_apostolic_decree_in_acts_can_bind_its_gentile_recipients_without_proving_the_permanent_obligation_of_every_earlier_rite:
  fixes abstention :: "'r"
    and apostolic afterPassion graveSin :: "'r \<Rightarrow> bool"
  assumes "apostolic abstention \<and> afterPassion abstention"
    "\<forall> r. apostolic r \<longrightarrow> \<not> graveSin r"
  shows "(afterPassion abstention \<and> \<not> graveSin abstention) \<and> \<not> (\<forall> r. afterPassion r \<longrightarrow> graveSin r)"
  using assms by blast

lemma the_temporary_food_rule_for_table_fellowship_and_the_moral_precept_can_occur_in_one_apostolic_decree_under_different_conditions_of_duration:
  fixes food moralNorm :: "'r"
    and decreed groundedInFellowship perSeWrong remainsBinding :: "'r \<Rightarrow> bool"
  assumes "decreed food \<and> decreed moralNorm"
    "groundedInFellowship food"
    "\<forall> r. groundedInFellowship r \<longrightarrow> \<not> remainsBinding r"
    "perSeWrong moralNorm"
    "\<forall> r. perSeWrong r \<longrightarrow> remainsBinding r"
  shows "(decreed food \<and> \<not> remainsBinding food) \<and> (decreed moralNorm \<and> remainsBinding moralNorm) \<and> food \<noteq> moralNorm"
  using assms by metis

lemma the_warning_in_galatians_five_is_a_reductio_of_treating_circumcision_as_a_postpassion_condition_of_christs_saving_benefit:
  fixes insistence :: "'a"
    and excludesBenefit grave :: "'a \<Rightarrow> bool"
  assumes "excludesBenefit insistence"
    "\<forall> a. excludesBenefit a \<longrightarrow> grave a"
  shows "grave insistence"
  using assms by blast

lemma the_prophetic_and_accomplished_professions_can_refer_to_one_event_even_though_repeating_the_prophetic_tense_after_its_occurrence_is_false:
  fixes promise accomplishedSign :: "'r"
    and sameEvent :: "'e"
    and refers :: "'r \<Rightarrow> 'e"
    and assertsFuture alreadyFulfilled incompatible falseProfession :: "'r \<Rightarrow> bool"
  assumes "refers promise = sameEvent \<and> refers accomplishedSign = sameEvent"
    "assertsFuture promise"
    "alreadyFulfilled promise"
    "\<forall> r. assertsFuture r \<longrightarrow> alreadyFulfilled r \<longrightarrow> incompatible r"
    "\<forall> r. incompatible r \<longrightarrow> falseProfession r"
    "\<not> falseProfession accomplishedSign"
  shows "(refers promise = refers accomplishedSign \<and> falseProfession promise \<and> \<not> falseProfession accomplishedSign) \<and> promise \<noteq> accomplishedSign"
proof -
  note falsehood = ritual_profession_can_be_assessed_for_truth[where assertsFuture=assertsFuture and fulfilled=alreadyFulfilled and incompatible=incompatible and falseProfession=falseProfession and rite=promise, OF assms(2-5)]
  from falsehood assms(1,6) show ?thesis by metis
qed

end
