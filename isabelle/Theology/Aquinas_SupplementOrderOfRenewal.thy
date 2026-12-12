theory Aquinas_SupplementOrderOfRenewal
  imports Aquinas_SupplementScopeOfRenewal
begin

lemma a_list_placing_conflagration_after_separation_implies_chronological_priority_only_if_its_order_is_temporal:
  fixes separation fire :: "nat"
    and date :: "nat \<Rightarrow> nat"
  assumes "separation < fire"
      "(\<forall> i j. i < j \<longrightarrow> date i < date j)"
  shows "date separation < date fire"
  using assms by blast

lemma a_literal_temporal_reading_of_augustines_second_sequence_places_the_loss_of_the_worlds_figure_after_judgment:
  fixes verdict punishment change :: "nat"
  assumes "verdict \<le> punishment \<and> punishment < change"
  shows "verdict < change"
  using assms by arith

lemma a_universal_death_before_the_advent_and_survival_without_interruption_until_that_advent_cannot_both_hold:
  fixes witness :: "'e"
    and diesBefore continuouslyAlive :: "'e \<Rightarrow> bool"
  assumes "continuouslyAlive witness"
      "(\<forall> x. continuouslyAlive x \<longrightarrow> \<not> diesBefore x)"
  shows "\<not> ((\<forall> x. diesBefore x))"
  using assms by blast

lemma classifying_every_operation_of_the_fire_as_execution_of_a_verdict_would_place_every_operation_after_the_verdict:
  fixes purgation :: "'e"
    and executes :: "'e \<Rightarrow> bool"
    and date :: "'e \<Rightarrow> nat"
    and verdict :: "nat"
  assumes "executes purgation"
      "(\<forall> x. executes x \<longrightarrow> verdict < date x)"
  shows "verdict < date purgation"
  using assms by blast

lemma the_psalms_preceding_fire_supplies_the_earlier_order_on_the_reading_of_the_advent_as_judgment:
  fixes fire advent verdict :: "nat"
  assumes "fire < advent"
      "advent = verdict"
  shows "fire < verdict"
  using assms by arith

lemma a_purification_requiring_passibility_precedes_the_resurrection_of_impassible_bodies_and_hence_the_judgment:
  fixes purge rise verdict :: "nat"
  assumes "purge < rise"
      "rise < verdict"
  shows "purge < verdict"
  using assms by arith

lemma preparation_precedes_judgment_through_renewal_glorification_and_resurrection_while_execution_follows_the_sentence:
  fixes preparation renewal glorification resurrection verdict execution :: "nat"
  assumes "preparation < renewal"
      "renewal = glorification"
      "glorification = resurrection"
      "resurrection < verdict"
      "verdict < execution"
  shows "preparation < verdict \<and> verdict < execution \<and> preparation < execution"
  using assms by arith

lemma a_belief_about_each_listed_event_does_not_settle_the_order_when_two_time_assignments_are_compatible_with_that_belief:
  fixes one other :: "'e"
    and target occurs :: "'e \<Rightarrow> bool"
    and timeA timeB :: "'e \<Rightarrow> nat"
  assumes "(\<forall> x. target x \<longrightarrow> occurs x)"
      "target one \<and> target other"
      "timeA one < timeA other \<and> timeB other < timeB one"
  shows "(occurs one \<and> occurs other) \<and> \<not> (timeB one < timeB other)"
  proof -
    have events: "occurs one \<and> occurs other" using assms(1,2) by blast
    with assms(3) show ?thesis by auto
  qed

lemma a_person_alive_at_the_beginning_can_die_before_the_later_judgment_and_thus_fall_under_the_universal_resurrection:
  fixes start death resurrection verdict :: "nat"
  assumes "start \<le> death"
      "death < resurrection"
      "resurrection < verdict"
  shows "start < verdict \<and> death < verdict"
  using assms by arith

lemma equating_consumption_with_annihilation_would_exclude_the_continued_bodies_of_the_wicked_from_consumption:
  fixes body :: "'e"
    and consumed persists :: "'e \<Rightarrow> bool"
  assumes "persists body"
      "(\<forall> x. consumed x \<longrightarrow> \<not> persists x)"
  shows "\<not> consumed body"
  using assms by blast

lemma if_consumption_simply_means_reduction_to_ashes_then_shared_reduction_places_both_groups_under_the_same_name:
  fixes just unjust :: "'e"
    and ashes consumed :: "'e \<Rightarrow> bool"
  assumes "ashes just \<and> ashes unjust"
      "(\<forall> x. ashes x \<longrightarrow> consumed x)"
  shows "consumed just \<and> consumed unjust"
  using assms by blast

lemma an_a_fortiori_rule_about_degrees_of_disorder_would_imply_purification_of_bodily_as_well_as_external_elements:
  fixes inner outer :: "nat"
    and requiresCleansing :: "nat \<Rightarrow> bool"
  assumes "outer \<le> inner"
      "requiresCleansing outer"
      "(\<forall> i j. i \<le> j \<longrightarrow> requiresCleansing i \<longrightarrow> requiresCleansing j)"
  shows "requiresCleansing inner"
  using assms by blast

lemma equal_natural_action_entails_equal_total_effect_only_if_every_effect_in_the_case_is_exclusively_natural:
  fixes just unjust :: "'e"
    and naturalEffect totalEffect :: "'e \<Rightarrow> nat"
  assumes "naturalEffect just = naturalEffect unjust"
      "(\<forall> x. totalEffect x = naturalEffect x)"
  shows "totalEffect just = totalEffect unjust"
  using assms by metis

lemma a_short_time_can_imply_insufficient_purification_only_if_the_rate_of_discharge_is_also_bounded:
  fixes duration rate debt :: "nat"
  assumes "duration * rate < debt"
  shows "\<not> debt \<le> duration * rate"
  using assms by arith

lemma a_common_physical_outcome_is_consistent_with_three_distinct_experiential_cases_before_judgment:
  fixes innocent cleansed wicked :: "'e"
    and ashes feelsPain :: "'e \<Rightarrow> bool"
  assumes "ashes innocent \<and> ashes cleansed \<and> ashes wicked"
      "\<not> feelsPain innocent \<and> feelsPain cleansed \<and> feelsPain wicked"
  shows "((\<exists> x. ashes x \<and> \<not> feelsPain x)) \<and> ((\<exists> x. ashes x \<and> feelsPain x)) \<and> ashes wicked"
  using assms by blast

lemma continued_existence_of_ashes_is_a_counterexample_to_identifying_disintegration_with_annihilation:
  fixes body :: "'e"
    and reduced annihilated :: "'e \<Rightarrow> bool"
  assumes "reduced body \<and> \<not> annihilated body"
  shows "\<not> ((\<forall> x. reduced x \<longrightarrow> annihilated x))"
  using assms by blast

lemma the_daniel_example_can_share_absence_of_pain_with_another_case_without_sharing_bodily_preservation:
  fixes children innocent :: "'e"
    and painful intact :: "'e \<Rightarrow> bool"
  assumes "\<not> painful children \<and> intact children"
      "\<not> painful innocent \<and> \<not> intact innocent"
  shows "(\<not> painful children \<and> \<not> painful innocent) \<and> \<not> ((\<forall> x. \<not> painful x \<longrightarrow> intact x))"
  using assms by blast

lemma purification_without_pain_in_one_elect_body_suffices_to_defeat_the_assumption_that_pain_is_intrinsic_to_all_material_purification:
  fixes recipient :: "'e"
    and purified pain :: "'e \<Rightarrow> bool"
  assumes "purified recipient \<and> \<not> pain recipient"
  shows "\<not> ((\<forall> x. purified x \<longrightarrow> pain x))"
  using assms by blast

lemma a_larger_rate_can_complete_in_one_interval_what_a_smaller_rate_requires_several_intervals_to_complete:
  fixes remaining :: "nat"
  assumes "1 < remaining"
  shows "1 * remaining = remaining \<and> 1 * 1 < remaining"
  using assms by simp

lemma different_functions_imply_different_instruments_only_under_a_one_function_per_instrument_rule:
  fixes earlier later :: "'e"
    and role :: "'e \<Rightarrow> nat"
  assumes "role earlier \<noteq> role later"
  shows "earlier \<noteq> later"
  using assms by auto

lemma a_rule_forbidding_any_descent_of_a_rewarded_instrument_would_exclude_descent_only_under_that_rule:
  fixes fire :: "'e"
    and rewarded whollyDescends :: "'e \<Rightarrow> bool"
  assumes "rewarded fire"
      "(\<forall> x. rewarded x \<longrightarrow> \<not> whollyDescends x)"
  shows "\<not> whollyDescends fire"
  using assms by blast

lemma an_earlier_preparation_and_a_later_origin_distinguish_the_two_media_without_excluding_their_subsequent_combination:
  fixes prepared generated :: "'e"
    and begins :: "'e \<Rightarrow> nat"
  assumes "begins prepared < begins generated"
  shows "prepared \<noteq> generated"
  using assms by auto

lemma identifying_the_psalms_preceding_fire_with_the_fire_around_the_enemies_transfers_the_second_function:
  fixes precedes enemiesFire :: "'e"
    and surroundsEnemies :: "'e \<Rightarrow> bool"
  assumes "surroundsEnemies enemiesFire"
      "precedes = enemiesFire"
  shows "surroundsEnemies precedes"
  using assms by simp

lemma the_two_glosses_on_daniel_support_two_functions_of_one_subject_under_their_proposed_coreference:
  fixes river flame :: "'e"
    and purifies punishes :: "'e \<Rightarrow> bool"
  assumes "purifies flame \<and> punishes river"
      "river = flame"
  shows "purifies river \<and> punishes river"
  using assms by auto

lemma opposite_destinations_for_the_luminous_and_the_coarse_aspects_exclude_the_descent_of_every_aspect_of_the_fire:
  fixes light coarse :: "'e"
    and belongs descends remainsAbove :: "'e \<Rightarrow> bool"
  assumes "belongs light \<and> belongs coarse"
      "remainsAbove light \<and> descends coarse"
      "(\<forall> x. remainsAbove x \<longrightarrow> \<not> descends x)"
  shows "((\<exists> x. belongs x \<and> descends x)) \<and> \<not> ((\<forall> x. belongs x \<longrightarrow> descends x))"
  using assms by blast

lemma removing_the_coarse_part_need_not_remove_the_luminous_part_when_their_destinations_differ:
  fixes coarse luminous :: "'e"
    and removed :: "'e \<Rightarrow> bool"
  assumes "removed coarse \<and> \<not> removed luminous"
  shows "coarse \<noteq> luminous \<and> \<not> ((\<forall> x. removed x))"
  using assms by auto

lemma adding_a_later_positive_contribution_is_consistent_with_a_positive_quantity_prepared_from_the_beginning:
  fixes prepared added :: "nat"
  assumes "0 < prepared"
      "0 < added"
  shows "0 < prepared \<and> prepared < prepared + added"
  using assms by arith

end
