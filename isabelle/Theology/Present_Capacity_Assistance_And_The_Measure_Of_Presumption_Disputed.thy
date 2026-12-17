theory Present_Capacity_Assistance_And_The_Measure_Of_Presumption_Disputed
  imports Confidence_Security_And_The_External_Means_Of_Great_Works_Disputed
begin

lemma pauls_striving_forward_would_count_as_presumption_only_if_aspiration_to_growth_exceeded_capacity_in_the_relevant_sense:
  fixes seeksFurtherGrowth presumptuous :: "'a \<Rightarrow> bool"
    and striving :: "'a"
  assumes "seeksFurtherGrowth striving"
    "\<forall> a. seeksFurtherGrowth a \<longrightarrow> presumptuous a"
  shows "presumptuous striving"
  using assms by blast

lemma aristotles_recommendation_to_seek_divine_things_does_not_by_itself_make_the_seeker_an_agent_of_divine_operations:
  fixes objectAboveAgent commendable :: "'a \<Rightarrow> bool"
    and contemplation :: "'a"
  assumes "objectAboveAgent contemplation"
    "commendable contemplation"
  shows "\<not> (\<forall> a. objectAboveAgent a \<longrightarrow> \<not> commendable a)"
  using assms by blast

lemma the_argument_from_second_corinthians_requires_every_lack_of_unaided_sufficiency_to_exclude_a_licit_act:
  fixes beyondUnaided licit :: "'a \<Rightarrow> bool"
    and goodThought :: "'a"
  assumes "beyondUnaided goodThought"
    "\<forall> a. beyondUnaided a \<longrightarrow> \<not> licit a"
  shows "\<not> licit goodThought"
  using assms by blast

lemma the_gloss_on_sirach_identifies_a_fault_in_claiming_an_undertaking_disproportioned_to_effective_capacity:
  fixes exceedsCapacity fitsCapacity prudentUndertaking :: "'a \<Rightarrow> bool"
    and project :: "'a"
  assumes "exceedsCapacity project"
    "\<forall> a. exceedsCapacity a \<longrightarrow> \<not> fitsCapacity a"
    "\<forall> a. prudentUndertaking a \<longrightarrow> fitsCapacity a"
  shows "\<not> prudentUndertaking project"
  by (rule an_undertaking_outside_ones_power_fails_the_measure_of_capacity[where exceedsCapacity=exceedsCapacity and fitsCapacity=fitsCapacity]) (use assms in auto)+

lemma a_capacity_acquired_through_growth_can_exceed_the_capacity_one_can_exercise_now:
  fixes now later task :: "nat"
  assumes "now < task"
    "task \<le> later"
  shows "now < task \<and> \<not> later < task"
  using assms by arith

lemma intellectual_union_with_a_divine_object_does_not_require_the_power_to_perform_what_is_proper_to_god:
  fixes unitesByIntellect properDivineOperation :: "'a \<Rightarrow> bool"
    and contemplation :: "'a"
  assumes "unitesByIntellect contemplation"
    "\<not> properDivineOperation contemplation"
  shows "\<not> (\<forall> a. unitesByIntellect a \<longrightarrow> properDivineOperation a)"
  using assms by blast

lemma a_work_unattainable_by_unaided_power_can_be_a_fitting_object_when_fitting_help_is_available:
  fixes withinHumanPower attainableWithDivineHelp promised fittingObject :: "'g \<Rightarrow> bool"
    and work :: "'g"
  assumes "\<not> withinHumanPower work"
    "attainableWithDivineHelp work"
    "promised work"
    "\<forall> g. attainableWithDivineHelp g \<longrightarrow> promised g \<longrightarrow> fittingObject g"
  shows "\<exists> g. fittingObject g \<and> \<not> withinHumanPower g"
  by (rule what_exceeds_human_power_can_still_be_a_fitting_object_of_the_hope_expressed_by_judith[where good=work and attainableWithDivineHelp=attainableWithDivineHelp and promised=promised]) (use assms in auto)+

lemma an_exclusive_connection_of_presumption_with_an_offense_against_the_spirit_would_exclude_the_wider_classification:
  fixes presumptuous specialOffense opposedToMagnanimity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "presumptuous act"
    "\<forall> a. presumptuous a \<longrightarrow> specialOffense a"
    "\<forall> a. specialOffense a \<longrightarrow> \<not> opposedToMagnanimity a"
  shows "\<not> opposedToMagnanimity act"
  using assms by blast

lemma a_small_undertaking_can_exceed_one_agents_capacity_while_a_larger_one_fits_anothers: "\<exists>small large weak strong :: nat. small < large \<and> weak < small \<and> large \<le> strong"
  by (rule a_smaller_undertaking_can_be_the_presumptuous_one)

lemma judging_the_presumptuous_by_what_they_actually_value_may_reveal_a_deficiency_in_genuine_excellence:
  fixes overratesFortune valuesExcellenceRightly :: "'a \<Rightarrow> bool"
    and judgmentCase :: "'a"
  assumes "overratesFortune judgmentCase"
    "\<forall> a. overratesFortune a \<longrightarrow> \<not> valuesExcellenceRightly a"
  shows "\<not> valuesExcellenceRightly judgmentCase"
  using assms by blast

lemma aristotles_excess_is_relative_to_deserved_measure_even_when_the_external_object_is_not_the_largest: "\<exists>small large weak strong :: nat. weak < small \<and> small < large \<and> large \<le> strong"
  using a_smaller_undertaking_can_be_the_presumptuous_one by blast

lemma an_expectation_of_divine_mercy_can_be_disordered_by_what_is_expected_and_also_by_the_claim_made_for_oneself:
  fixes claimed fittingToDivineOrder :: "'g \<Rightarrow> bool"
    and outcome :: "'g"
  assumes "claimed outcome"
    "\<not> fittingToDivineOrder outcome"
  shows "\<not> (\<forall> g. claimed g \<longrightarrow> fittingToDivineOrder g)"
  by (rule a_claim_about_divine_aid_can_be_misplaced_even_when_the_divine_power_itself_is_not_limited[where requestedOutcome=outcome]) (use assms in auto)+

lemma a_modest_honor_can_require_measure_even_though_the_habit_concerning_great_honors_has_different_matter:
  fixes measured great belongsToMagnanimity :: "'h \<Rightarrow> bool"
    and modest :: "'h"
  assumes "measured modest"
    "\<not> great modest"
    "\<forall> h. belongsToMagnanimity h \<longrightarrow> great h"
  shows "\<exists> h. measured h \<and> \<not> belongsToMagnanimity h"
  by (rule moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity[where modestHonor=modest and great=great]) (use assms in auto)+

lemma mistaking_the_quantity_of_a_real_gift_and_mistaking_fortune_for_moral_worth_are_different_errors_of_estimation:
  fixes wealthy virtuous :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and actualKnowledge estimatedKnowledge :: "nat"
  assumes "actualKnowledge < estimatedKnowledge"
    "wealthy person"
    "\<not> virtuous person"
  shows "actualKnowledge \<noteq> estimatedKnowledge \<and> \<not> (\<forall> p. wealthy p \<longrightarrow> virtuous p)"
  using assms by auto

end
