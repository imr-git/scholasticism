theory Aquinas_TheOrderChosenAndTheOrdersWithinPower
  imports Aquinas_PreventingAnEventAndUndoingItsPast
begin

lemma foreknowledge_of_only_the_actual_works_restricts_power_only_if_ability_entails_actual_prediction:
  fixes canDo foreseen enactedWork :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. canDo e \<longrightarrow> foreseen e"
    "\<forall> e. foreseen e \<longrightarrow> enactedWork e"
  shows "(\<forall> e. canDo e \<longrightarrow> enactedWork e) \<and> \<not> (\<exists> e. canDo e \<and> \<not> enactedWork e)"
  using assms by auto

lemma confining_possible_works_to_present_obligations_forces_them_all_into_the_actual_order:
  fixes possible owed enactedWork :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. possible e \<longrightarrow> owed e"
    "\<forall> e. owed e \<longrightarrow> enactedWork e"
  shows "(\<forall> e. possible e \<longrightarrow> enactedWork e) \<and> (\<forall> e. (\<not> enactedWork e) \<longrightarrow> \<not> possible e)"
  using assms by auto

lemma a_unique_fitting_order_for_these_things_would_exhaust_power_only_if_the_things_themselves_are_fixed:
  fixes actualThings actualOrder :: "'kind"
    and fits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> ordCase. possible ordCase \<longrightarrow> fits ordCase actualThings"
    "\<forall> ordCase. fits ordCase actualThings \<longrightarrow> ordCase = actualOrder"
  shows "(\<forall> ordCase. possible ordCase \<longrightarrow> ordCase = actualOrder) \<and> \<not> (\<exists> ordCase. possible ordCase \<and> ordCase \<noteq> actualOrder)"
  using assms by auto

lemma the_unrequested_legions_disprove_the_identity_of_ability_and_performance_for_petition_and_assistance:
  fixes son father :: "'person"
    and petition relief :: "'kind"
    and canDo did :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "canDo son petition"
    "\<not> did son petition"
    "canDo father relief"
    "\<not> did father relief"
  shows "\<not> (\<forall> w. canDo son w \<longrightarrow> did son w) \<and> \<not> (\<forall> w. canDo father w \<longrightarrow> did father w)"
  using matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response[where son=son and father=father and request=petition and provision=relief and canDo=canDo and did=did, OF assms] by blast

lemma two_distinct_orders_fitting_the_end_refute_a_necessitating_rule_from_one_natural_mode_of_production:
  fixes chosen other :: "'kind"
    and fitting possible enacted :: "'kind \<Rightarrow> bool"
  assumes "other \<noteq> chosen"
    "fitting other"
    "\<forall> w. fitting w \<longrightarrow> possible w"
    "\<forall> w. enacted w \<longrightarrow> w = chosen"
  shows "(\<exists> w. possible w \<and> \<not> enacted w) \<and> \<not> (\<forall> w. possible w \<longrightarrow> enacted w)"
  using other_fitting_orders_are_within_divine_power[where chosen=chosen and other=other and fitting=fitting and possible=possible and made=enacted, OF assms] by blast

lemma an_alternative_order_can_contain_a_foreseen_work_without_making_it_part_of_the_actual_decree:
  fixes actual other :: "'kind"
    and foreseen enactedWork :: "'kind \<Rightarrow> bool"
  assumes "\<not> enactedWork actual"
    "enactedWork other"
    "\<forall> ordCase. foreseen ordCase \<longrightarrow> enactedWork ordCase"
    "\<forall> ordCase. enactedWork ordCase \<longrightarrow> foreseen ordCase"
  shows "(\<exists> ordCase. enactedWork ordCase \<and> foreseen ordCase) \<and> \<not> foreseen actual \<and> actual \<noteq> other"
  using an_alternative_work_can_be_foreknown_there_without_being_foreknown_as_actual[where actual=actual and other=other and foreknown=foreseen and performed=enactedWork, OF assms] assms(1,2) by metis

lemma an_unperformed_possible_work_separates_absolute_power_from_the_execution_of_an_actual_command:
  fixes alternative :: "'kind"
    and willed performed possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. willed w \<longrightarrow> performed w"
    "\<forall> w. performed w \<longrightarrow> possible w"
    "possible alternative"
    "\<not> willed alternative"
  shows "(\<forall> w. willed w \<longrightarrow> possible w) \<and> \<not> (\<forall> w. possible w \<longrightarrow> willed w) \<and> (\<exists> w. possible w \<and> \<not> willed w)"
  using the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative[where alternative=alternative and willed=willed and performed=performed and possible=possible, OF assms] assms(3,4) by blast

lemma what_would_be_just_if_done_can_exceed_what_the_present_order_requires:
  fixes alternative :: "'kind"
    and wouldBeJust owed performed :: "'kind \<Rightarrow> bool"
  assumes "wouldBeJust alternative"
    "\<not> performed alternative"
    "\<forall> x. owed x \<longrightarrow> performed x"
  shows "(wouldBeJust alternative \<and> \<not> owed alternative) \<and> \<not> (\<forall> x. wouldBeJust x \<longrightarrow> owed x)"
  using conditional_justice_of_an_alternative_does_not_make_it_obligatory[where alternative=alternative and wouldBeJust=wouldBeJust and owed=owed and performed=performed, OF assms] by blast

lemma the_unique_order_fitting_one_collection_leaves_room_for_another_good_order_of_a_different_collection:
  fixes firstThings otherThings firstOrder otherOrder :: "'kind"
    and fits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> ordCase. fits ordCase firstThings \<longrightarrow> ordCase = firstOrder"
    "fits otherOrder otherThings"
    "otherOrder \<noteq> firstOrder"
  shows "otherThings \<noteq> firstThings \<and> \<not> fits otherOrder firstThings \<and> (\<exists> ordCase c. fits ordCase c \<and> ordCase \<noteq> firstOrder)"
  using assms by metis

end
