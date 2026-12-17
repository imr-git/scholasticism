theory Those_For_Whom_One_Offers_And_The_Two_Effects_In_Reception
  imports The_Measure_Of_Satisfaction_And_The_Preservation_Of_Freedom
begin

lemma transferring_the_recipient_restriction_from_baptism_would_work_only_if_a_shared_sacramental_genus_exhausted_the_meals_roles:
  fixes absent :: "'p"
    and receives benefits :: "'p \<Rightarrow> bool"
  assumes "\<not> receives absent"
    "\<forall> p. benefits p \<longrightarrow> receives p"
  shows "\<not> benefits absent"
  using assms by blast

lemma the_rule_for_receiving_a_sacrament_can_hold_while_an_offering_is_made_on_behalf_of_someone_else:
  fixes celebrant absent :: "'p"
    and receives offeredFor :: "'p \<Rightarrow> bool"
  assumes "receives celebrant"
    "offeredFor absent"
    "\<not> receives absent"
  shows "(\<exists> p. receives p) \<and> (\<exists> p. offeredFor p \<and> \<not> receives p)"
  by (rule the_recipient_of_a_sacrament_and_the_beneficiary_of_an_offering_can_differ[where celebrant=celebrant and beneficiary=absent and receives=receives and offeredFor=offeredFor, OF assms(1-3)])

lemma benefit_from_anothers_offering_would_disregard_ones_own_disposition_only_if_being_named_in_the_offering_were_sufficient_for_every_benefit:
  fixes absent :: "'p"
    and offeredFor participates attains :: "'p \<Rightarrow> bool"
  assumes "offeredFor absent"
    "\<not> participates absent"
    "\<forall> p. offeredFor p \<longrightarrow> attains p"
  shows "attains absent \<and> \<not> participates absent"
  using assms by blast

lemma an_offering_for_another_can_have_a_personal_disposition_condition_without_requiring_the_persons_current_communion:
  fixes absent :: "'p"
    and offeredFor receives joined benefits :: "'p \<Rightarrow> bool"
  assumes "offeredFor absent"
    "\<not> receives absent"
    "joined absent"
    "\<forall> p. offeredFor p \<longrightarrow> joined p \<longrightarrow> benefits p"
  shows "(benefits absent \<and> \<not> receives absent) \<and> \<not> (\<forall> p. benefits p \<longrightarrow> receives p)"
  using assms by blast

lemma inferring_a_greater_effect_from_a_greater_count_of_hosts_requires_counting_hosts_as_independent_causes_of_the_effect_in_other_people:
  fixes fewer more :: "'r"
    and moreHosts moreOfferings largerBenefit :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "moreHosts more fewer"
    "\<forall> x y. moreHosts x y \<longrightarrow> moreOfferings x y"
    "\<forall> x y. moreOfferings x y \<longrightarrow> largerBenefit x y"
  shows "largerBenefit more fewer"
  using assms by blast

lemma different_amounts_received_at_one_celebration_cannot_by_themselves_measure_the_whole_christ_received:
  fixes first second :: "'p"
    and amount :: "'p \<Rightarrow> nat"
    and gift :: "'p \<Rightarrow> 'b"
    and christ :: "'b"
  assumes "amount first \<noteq> amount second"
    "gift first = christ"
    "gift second = christ"
  shows "gift first = gift second \<and> \<not> (\<forall> p q. gift p = gift q \<longrightarrow> amount p = amount q)"
  by (rule unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients[where first=first and second=second and portion=amount and receivedBody=gift and christ=christ, OF assms(1-3)])

lemma intercession_for_other_people_supports_a_possible_benefit_under_the_premise_that_the_intercession_has_a_purpose:
  fixes absent :: "'p"
    and named mayBenefit :: "'p \<Rightarrow> bool"
  assumes "named absent"
    "\<forall> p. named p \<longrightarrow> mayBenefit p"
  shows "\<exists> p. named p \<and> mayBenefit p"
  using assms by blast

lemma the_canons_petition_for_receivers_and_its_commemoration_of_others_have_distinct_scopes_even_within_one_offering:
  fixes recipient absent :: "'p"
    and receives offeredFor :: "'p \<Rightarrow> bool"
  assumes "receives recipient"
    "offeredFor recipient"
    "offeredFor absent \<and> \<not> receives absent"
  shows "(\<exists> p. receives p \<and> offeredFor p) \<and> \<not> (\<forall> p. offeredFor p \<longrightarrow> receives p)"
  by (rule persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving[where recipient=recipient and absent=absent and receives=receives and offeredFor=offeredFor, OF assms(1-3)])

lemma permitting_communion_with_daily_faults_would_preclude_all_impediment_only_if_every_spiritual_eater_received_every_effect:
  fixes communicant :: "'p"
    and spiritualEater fullEffect :: "'p \<Rightarrow> bool"
  assumes "spiritualEater communicant"
    "\<forall> p. spiritualEater p \<longrightarrow> fullEffect p"
  shows "fullEffect communicant"
  using assms by blast

lemma an_habitual_mode_of_spiritual_eating_need_not_include_the_actual_act_of_undistracted_reception:
  fixes person :: "'p"
    and habitual actual habitualEffect :: "'p \<Rightarrow> bool"
  assumes "habitual person \<and> \<not> actual person"
    "\<forall> p. habitual p \<longrightarrow> habitualEffect p"
  shows "habitualEffect person \<and> \<not> (\<forall> p. habitualEffect p \<longrightarrow> actual p)"
  using assms by blast

lemma limiting_the_obstacles_to_baptism_cannot_by_itself_exclude_an_obstacle_to_an_additional_eucharistic_effect:
  fixes venial :: "'f"
    and feigned blocksEffect :: "'f \<Rightarrow> bool"
  assumes "\<not> feigned venial"
    "\<forall> f. blocksEffect f \<longrightarrow> feigned f"
  shows "\<not> blocksEffect venial"
  using assms by blast

lemma generation_of_a_standing_habit_and_the_actual_delight_of_eating_give_different_conditions_of_completion:
  fixes habit delight :: "'e"
    and impeded :: "'e \<Rightarrow> bool"
  assumes "\<not> impeded habit"
    "impeded delight"
  shows "habit \<noteq> delight \<and> \<not> (\<forall> e. \<not> impeded e)"
  using assms by metis

lemma removal_of_past_faults_would_exclude_an_obstacle_from_current_distraction_only_if_the_removal_predicate_had_the_same_temporal_scope:
  fixes fault :: "'f"
    and removed blocks :: "'f \<Rightarrow> bool"
  assumes "removed fault"
    "\<forall> f. removed f \<longrightarrow> \<not> blocks f"
  shows "\<not> blocks fault"
  using assms by blast

lemma a_rule_removing_obstacles_from_earlier_faults_does_not_extend_automatically_to_a_current_fault_at_the_moment_of_reception:
  fixes pastCase currentCase :: "'f"
    and past blocks :: "'f \<Rightarrow> bool"
  assumes "past pastCase"
    "\<forall> f. past f \<longrightarrow> \<not> blocks f"
    "blocks currentCase"
  shows "\<not> blocks pastCase \<and> \<not> past currentCase \<and> pastCase \<noteq> currentCase"
  using assms by metis

lemma damascenes_coal_image_requires_active_desire_for_the_illumination_it_describes:
  fixes person :: "'p"
    and unimpededDesire fullIllumination :: "'p \<Rightarrow> bool"
  assumes "\<not> unimpededDesire person"
    "\<forall> p. fullIllumination p \<longrightarrow> unimpededDesire p"
  shows "\<not> fullIllumination person"
  using assms by blast

lemma a_past_fault_and_a_current_distraction_can_yield_different_results_for_delight_even_with_growth_in_habitual_charity:
  fixes recollected distracted :: "'p"
    and grows delights :: "'p \<Rightarrow> bool"
  assumes "grows recollected \<and> grows distracted"
    "delights recollected \<and> \<not> delights distracted"
  shows "(grows distracted \<and> \<not> delights distracted) \<and> recollected \<noteq> distracted \<and> \<not> (\<forall> p. grows p \<longrightarrow> delights p)"
  using assms by metis

end
