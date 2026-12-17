theory The_Proper_Use_Of_Wealth_And_The_Givers_Disposition_Disputed
  imports Quarrels_Their_Causes_And_Different_Measures_Of_Gravity_Disputed Liberality_And_Use
begin

lemma the_argument_from_self_provision_assumes_that_giving_more_to_others_conflicts_with_every_natural_order_of_care:
  fixes givesMoreToOthers contraryToNature virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "givesMoreToOthers act"
    "\<forall> a. givesMoreToOthers a \<longrightarrow> contraryToNature a"
    "\<forall> a. virtuous a \<longrightarrow> \<not> contraryToNature a"
  shows "\<not> virtuous act"
  using assms by blast

lemma the_argument_from_wealth_as_an_instrument_requires_that_giving_deprive_the_donor_of_the_means_needed_for_happiness:
  fixes gives exhaustsNecessary enablesActivity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "gives act"
    "\<forall> a. gives a \<longrightarrow> exhaustsNecessary a"
    "\<forall> a. exhaustsNecessary a \<longrightarrow> \<not> enablesActivity a"
  shows "\<not> enablesActivity act"
  using assms by blast

lemma the_objection_from_connecting_the_virtues_uses_large_expenditure_as_a_measure_of_the_habit:
  fixes spendsMuch morallyVirtuous :: "'p \<Rightarrow> bool"
    and spendthrift :: "'p"
  assumes "spendsMuch spendthrift"
    "\<not> morallyVirtuous spendthrift"
  shows "\<not> (\<forall> p. spendsMuch p \<longrightarrow> morallyVirtuous p)"
  using assms by blast

lemma ambroses_observation_about_gospel_teaching_places_just_liberality_among_the_virtues:
  fixes taughtAsGood belongsToVirtue :: "'a \<Rightarrow> bool"
    and justLiberality :: "'a"
  assumes "taughtAsGood justLiberality"
    "\<forall> a. taughtAsGood a \<longrightarrow> belongsToVirtue a"
  shows "belongsToVirtue justLiberality"
  using assms by blast

lemma spending_more_on_others_can_leave_sufficient_resources_for_oneself_and_ones_dependents:
  fixes required :: nat
  shows "\<exists>household::nat. \<exists>gift::nat. \<exists>resources::nat.
    required \<le> household \<and> household < gift \<and> household + gift = resources"
  apply (rule exI[where x=required])
  apply (rule exI[where x="required+1"])
  apply (rule exI[where x="required+(required+1)"])
  by simp

lemma elishas_case_of_a_change_of_station_does_not_identify_all_liberality_with_exhausting_the_means_of_future_service:
  fixes changesStation continuingDomesticObligation givesAll :: "'p \<Rightarrow> bool"
    and elisha :: "'p"
  assumes "changesStation elisha"
    "givesAll elisha"
    "\<forall> p. changesStation p \<longrightarrow> \<not> continuingDomesticObligation p"
  shows "\<exists> p. givesAll p \<and> \<not> continuingDomesticObligation p"
  by (rule a_change_of_station_can_make_a_comprehensive_gift_different_from_exhausting_resources_under_continuing_obligations[where changesStation=changesStation and elisha=elisha]) (use assms in auto)+

lemma the_quantity_of_a_transfer_cannot_determine_the_givers_liberal_disposition:
  fixes amount :: "'g \<Rightarrow> 'm"
    and disposition :: "'g \<Rightarrow> 'i"
    and sincere ostentatious :: "'g"
  assumes "amount sincere = amount ostentatious"
    "disposition sincere \<noteq> disposition ostentatious"
  shows "\<not> (\<forall> x y. amount x = amount y \<longrightarrow> disposition x = disposition y)"
  by (rule equal_transfers_can_differ_in_generosity_of_intention[where first=sincere and second=ostentatious]) (use assms in auto)+

lemma eliminating_justice_from_a_division_into_operations_and_passions_still_allows_an_external_object_of_those_passions:
  fixes concernsActs concernsPassions concernsExternal :: "'v \<Rightarrow> bool"
    and liberality :: "'v"
  assumes "concernsActs liberality \<or> concernsPassions liberality"
    "\<not> concernsActs liberality"
    "\<forall> v. concernsPassions v \<longrightarrow> \<not> concernsExternal v"
  shows "\<not> concernsExternal liberality"
  using assms by blast

lemma natural_wealth_falls_outside_the_proposed_account_only_if_money_means_coined_currency_alone:
  fixes transferable coin :: "'g \<Rightarrow> bool"
    and produce :: "'g"
  assumes "transferable produce"
    "\<not> coin produce"
  shows "\<not> (\<forall> g. transferable g \<longrightarrow> coin g)"
  using assms by blast

lemma excluding_external_goods_from_liberality_requires_that_two_distinct_virtues_cannot_concern_the_same_material_thing:
  fixes concerns :: "'v \<Rightarrow> 'g \<Rightarrow> bool"
    and justice liberality :: "'v"
    and wealth :: "'g"
  assumes "concerns justice wealth"
    "justice \<noteq> liberality"
    "\<forall> v w g. concerns v g \<longrightarrow> concerns w g \<longrightarrow> v = w"
  shows "\<not> concerns liberality wealth"
  using assms by blast

lemma aristotles_mean_about_wealth_supplies_a_case_of_liberality_concerning_an_external_good:
  fixes regulatesUse concerns :: "'v \<Rightarrow> 'g \<Rightarrow> bool"
    and liberality :: "'v"
    and wealth :: "'g"
  assumes "regulatesUse liberality wealth"
    "\<forall> v g. regulatesUse v g \<longrightarrow> concerns v g"
  shows "concerns liberality wealth"
  using assms by blast

lemma the_passion_moderated_by_liberality_can_have_an_external_possession_as_its_object:
  fixes moderates :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and hasObject :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and liberality :: "'v"
    and affection :: "'p"
    and wealth :: "'g"
  assumes "moderates liberality affection"
    "hasObject affection wealth"
  shows "\<exists> p. moderates liberality p \<and> hasObject p wealth"
  using assms by blast

lemma a_good_measurable_in_money_can_belong_to_the_broad_sense_of_wealth_without_being_coin:
  fixes measurable pecunia coin :: "'g \<Rightarrow> bool"
    and possession :: "'g"
  assumes "measurable possession"
    "\<forall> g. measurable g \<longrightarrow> pecunia g"
    "\<not> coin possession"
  shows "\<exists> g. pecunia g \<and> \<not> coin g"
  using assms by blast

lemma a_single_transfer_can_present_a_question_about_equality_and_a_question_about_the_givers_affection:
  fixes externalObject :: "'t \<Rightarrow> 'g"
    and affectionOfGiver :: "'t \<Rightarrow> 'p"
    and assessesEquality :: "'g \<Rightarrow> bool"
    and moderates :: "'p \<Rightarrow> bool"
    and transfer :: "'t"
  assumes "assessesEquality (externalObject transfer)"
    "moderates (affectionOfGiver transfer)"
  shows "\<exists> t. assessesEquality (externalObject t) \<and> moderates (affectionOfGiver t)"
  using assms by blast

lemma the_objection_to_use_as_a_proper_act_treats_all_uses_of_money_as_formally_identical:
  fixes properAct :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and justice liberality :: "'v"
    and use :: "'a"
  assumes "properAct justice use"
    "justice \<noteq> liberality"
    "\<forall> v w a. properAct v a \<longrightarrow> properAct w a \<longrightarrow> v = w"
  shows "\<not> properAct liberality use"
  using assms by blast

lemma acquisition_and_preservation_challenge_a_definition_requiring_every_relevant_act_to_be_a_present_use:
  fixes pertainsToLiberality presentUse :: "'a \<Rightarrow> bool"
    and preserving :: "'a"
  assumes "pertainsToLiberality preserving"
    "\<not> presentUse preserving"
  shows "\<not> (\<forall> a. pertainsToLiberality a \<longrightarrow> presentUse a)"
  using assms by blast

lemma senecas_denial_of_a_gift_to_oneself_leaves_a_case_of_personal_expenditure_as_a_use_of_wealth:
  fixes use giftToAnother :: "'a \<Rightarrow> bool"
    and expense :: "'a"
  assumes "use expense"
    "\<not> giftToAnother expense"
  shows "\<not> (\<forall> a. use a \<longrightarrow> giftToAnother a)"
  using assms by blast

lemma aristotles_rule_about_using_the_object_of_a_virtue_applies_to_the_liberal_person_and_wealth:
  fixes hasRelevantVirtue usesWell :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and giver :: "'p"
    and wealth :: "'g"
  assumes "hasRelevantVirtue giver wealth"
    "\<forall> p g. hasRelevantVirtue p g \<longrightarrow> usesWell p g"
  shows "usesWell giver wealth"
  using assms by blast

lemma justice_and_magnificence_add_distinct_aspects_to_the_use_of_external_goods:
  fixes usesWealth dueToAnother supportsGreatWork :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "usesWealth payment"
    "dueToAnother payment"
    "supportsGreatWork payment"
  shows "\<exists> a. usesWealth a \<and> dueToAnother a \<and> supportsGreatWork a"
  using assms by blast

lemma keeping_a_resource_ready_can_belong_to_the_virtue_indirectly_through_an_order_to_future_use:
  fixes prepares :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and properUse belongsToVirtue :: "'a \<Rightarrow> bool"
    and preservation distribution :: "'a"
  assumes "prepares preservation distribution"
    "properUse distribution"
    "\<forall> a b. prepares a b \<longrightarrow> properUse b \<longrightarrow> belongsToVirtue a"
  shows "belongsToVirtue preservation"
  using assms by blast

lemma personal_expense_and_a_gift_to_another_can_both_be_uses_of_wealth_even_though_only_one_is_a_gift:
  fixes expense gift disbursement :: "'a \<Rightarrow> bool"
    and provision donation :: "'a"
  assumes "expense provision \<and> \<not> gift provision"
    "gift donation"
    "\<forall> a. expense a \<or> gift a \<longrightarrow> disbursement a"
  shows "(disbursement provision \<and> \<not> gift provision) \<and> disbursement donation"
  using assms by blast

end
