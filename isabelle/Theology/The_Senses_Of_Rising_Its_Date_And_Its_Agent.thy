theory The_Senses_Of_Rising_Its_Date_And_Its_Agent
  imports Who_Receives_The_Effects_Of_The_Descent
begin

lemma resurrection_would_be_excluded_if_fall_meant_sin_and_dissolution_meant_return_to_dust:
  fixes christ :: "'p"
    and sinful decomposed rises :: "'p \<Rightarrow> bool"
  assumes "\<not> sinful christ"
    "\<not> decomposed christ"
    "\<forall> p. rises p \<longrightarrow> sinful p \<or> decomposed p"
  shows "\<not> rises christ"
  using assms by blast

lemma the_separation_constitutive_of_death_supplies_a_sense_of_dissolution_without_any_return_to_dust:
  fixes christ :: "'p"
    and separated dissolved sinful :: "'p \<Rightarrow> bool"
  assumes "separated christ"
    "\<not> dissolved christ"
    "\<not> sinful christ"
  shows "(separated christ \<and> \<not> dissolved christ) \<and> \<not> sinful christ \<and> \<not> (\<forall> p. separated p \<longleftrightarrow> dissolved p)"
proof -
  have distinction: "(separated christ \<and> \<not> dissolved christ) \<and> \<not> (\<forall> p. separated p \<longleftrightarrow> dissolved p)" by (rule separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption[where body=christ and separated=separated and dissolved=dissolved, OF assms(1-2)])
  with assms(3) show ?thesis by blast
qed

lemma already_supreme_personal_union_would_exclude_higher_rank_if_every_rising_increased_personal_rank:
  fixes christ :: "'p"
    and canIncreaseInPerson rises :: "'p \<Rightarrow> bool"
  assumes "\<not> canIncreaseInPerson christ"
    "\<forall> p. rises p \<longrightarrow> canIncreaseInPerson p"
  shows "\<not> rises christ"
  using assms by blast

lemma restored_animation_can_raise_the_condition_of_a_nature_without_a_change_of_person:
  fixes earlier later :: "'t"
    and unitedToWord animated :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. unitedToWord t"
    "\<not> animated earlier"
    "animated later"
  shows "(unitedToWord earlier \<and> unitedToWord later) \<and> (animated later \<and> earlier \<noteq> later)"
  using assms by metis

lemma sufficiency_of_the_passion_would_exclude_a_further_end_if_salvation_consisted_only_in_removing_guilt_and_penalty:
  fixes passion :: "'e"
    and removedFault noFurtherEnd :: "'e \<Rightarrow> bool"
  assumes "removedFault passion"
    "\<forall> e. removedFault e \<longrightarrow> noFurtherEnd e"
  shows "noFurtherEnd passion"
  using assms by blast

lemma the_removal_of_evil_and_the_beginning_of_a_positive_good_give_distinct_orders_of_efficacy:
  fixes guilt newLife :: "'g"
    and removed begun :: "'g \<Rightarrow> bool"
  assumes "removed guilt \<and> \<not> begun guilt"
    "begun newLife"
  shows "(removed guilt \<and> begun newLife) \<and> guilt \<noteq> newLife"
  using assms by metis

lemma lukes_two_coordinated_predicates_place_both_suffering_and_rising_in_the_announced_economy:
  fixes passion rising :: "'e"
    and required :: "'e \<Rightarrow> bool"
  assumes "required passion \<and> required rising"
    "passion \<noteq> rising"
  shows "\<exists> a b. a \<noteq> b \<and> required a \<and> required b"
  using assms by blast

lemma justice_in_the_recompense_for_humility_applies_specifically_to_glorious_resurrection:
  fixes christ :: "'p"
    and passion glory :: "'g"
    and bears awarded :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and corresponds :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "bears christ passion"
    "\<forall> p g. bears p g \<longrightarrow> corresponds g glory \<longrightarrow> awarded p glory"
    "corresponds passion glory"
  shows "awarded christ glory"
  by (rule opposed_humiliation_and_exaltation_can_be_paired_by_respect[where christ=christ and ordeal=passion and honor=glory and bears=bears and awarded=awarded and corresponding=corresponds, OF assms(1-3)])

lemma the_members_later_date_would_apply_to_the_head_only_on_a_timing_rule_for_every_likeness:
  fixes head member :: "'p"
    and date :: "'p \<Rightarrow> 't"
    and conforms :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "conforms member head"
    "\<forall> p q. conforms p q \<longrightarrow> date p = date q"
  shows "date head = date member"
  using assms by metis

lemma conformity_in_nature_does_not_require_identity_in_power_or_date_of_resurrection:
  fixes head member :: "'p"
    and sharesNature :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and date :: "'p \<Rightarrow> 't"
  assumes "sharesNature head member"
    "date head \<noteq> date member"
  shows "sharesNature head member \<and> \<not> (\<forall> p q. sharesNature p q \<longrightarrow> date p = date q)"
  using assms by blast

lemma impossibility_of_being_held_would_mean_instant_rising_if_every_remain_were_compulsory:
  fixes interval :: "'t"
    and remained compelled :: "'t \<Rightarrow> bool"
  assumes "\<not> compelled interval"
    "\<forall> t. remained t \<longrightarrow> compelled t"
  shows "\<not> remained interval"
  using assms by blast

lemma a_freely_chosen_interval_is_compatible_with_the_impossibility_of_compulsory_detention:
  fixes time :: "'t"
    and impeded stayed canLeave :: "'t \<Rightarrow> bool"
  assumes "\<not> impeded time"
    "\<forall> t. \<not> impeded t \<longrightarrow> canLeave t"
    "stayed time"
  shows "(canLeave time \<and> stayed time) \<and> \<not> (\<forall> t. stayed t \<longrightarrow> impeded t)"
  by (rule a_visitor_may_remain_voluntarily_after_the_impediment_to_exit_has_been_removed[where time=time and blocked=impeded and stays=stayed and canLeave=canLeave, OF assms(1-3)])

lemma a_sunrise_boundary_would_exclude_an_event_before_sunrise_from_the_new_day:
  fixes rising :: "'t"
    and beforeSunrise thirdDay :: "'t \<Rightarrow> bool"
  assumes "beforeSunrise rising"
    "\<forall> t. beforeSunrise t \<longrightarrow> \<not> thirdDay t"
  shows "\<not> thirdDay rising"
  using assms by blast

lemma dawn_can_count_in_the_third_calendar_day_while_some_darkness_remains:
  fixes dawn :: "'t"
    and darkness thirdDate daylight :: "'t \<Rightarrow> bool"
  assumes "darkness dawn"
    "thirdDate dawn"
    "\<not> daylight dawn"
  shows "(thirdDate dawn \<and> darkness dawn) \<and> \<not> (\<forall> t. thirdDate t \<longrightarrow> daylight t)"
  using assms by blast

lemma matthews_prediction_gives_a_date_for_rising_distinct_from_the_treatment_it_predicts:
  fixes rising :: "'e"
    and third :: "'t"
    and predicted actual :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "predicted rising third"
    "\<forall> e t. predicted e t \<longrightarrow> actual e t"
  shows "actual rising third"
  using assms by blast

lemma the_earlier_resuscitations_would_defeat_priority_in_returning_to_life_under_the_broad_description:
  fixes earlier christ :: "'p"
    and returned :: "'p \<Rightarrow> bool"
    and before :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "returned earlier"
    "before earlier christ"
  shows "\<not> (\<forall> p. returned p \<longrightarrow> \<not> before p christ)"
  using assms by blast

lemma someone_who_returns_to_mortal_life_is_an_earlier_instance_of_return_but_not_of_perfect_resurrection:
  fixes earlier christ :: "'p"
    and returns diesAgain perfect :: "'p \<Rightarrow> bool"
  assumes "returns earlier"
    "diesAgain earlier"
    "\<forall> p. perfect p \<longrightarrow> \<not> diesAgain p"
    "perfect christ"
  shows "(returns earlier \<and> \<not> perfect earlier) \<and> perfect christ"
  by (rule an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection[where earlier=earlier and christ=christ and returnsToLife=returns and diesAgain=diesAgain and perfectRising=perfect, OF assms(1-4)])

lemma the_order_of_matthews_narration_would_defeat_priority_if_it_fixed_both_the_time_and_kind_of_the_rising:
  fixes saint christ :: "'p"
    and earlier :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and definitive :: "'p \<Rightarrow> bool"
  assumes "earlier saint christ"
    "definitive saint"
  shows "\<not> (\<forall> p. definitive p \<longrightarrow> \<not> earlier p christ)"
  using assms by blast

lemma two_readings_of_matthews_saints_can_each_preserve_priority_in_immortal_rising:
  fixes earlier definitive :: "bool"
  assumes "\<not> earlier \<or> \<not> definitive"
  shows "\<not> (earlier \<and> definitive)"
  using assms by blast

lemma an_earlier_reception_of_grace_would_imply_earlier_glory_only_if_their_orders_of_priority_matched:
  fixes father :: "'p"
    and graceEarlier gloryEarlier :: "'p \<Rightarrow> bool"
  assumes "graceEarlier father"
    "\<forall> p. graceEarlier p \<longrightarrow> gloryEarlier p"
  shows "gloryEarlier father"
  using assms by blast

lemma the_time_of_a_preparation_need_not_be_the_time_of_its_fulfillment_in_glory:
  fixes father :: "'p"
    and earlierGrace earlierGlory :: "'p \<Rightarrow> bool"
  assumes "earlierGrace father"
    "\<not> earlierGlory father"
  shows "\<not> (\<forall> p. earlierGrace p \<longrightarrow> earlierGlory p)"
  using assms by blast

lemma the_firstfruits_gloss_assigns_priority_in_dignity_as_well_as_time:
  fixes christ :: "'p"
    and firstfruits firstInTime firstInRank :: "'p \<Rightarrow> bool"
  assumes "firstfruits christ"
    "\<forall> p. firstfruits p \<longrightarrow> firstInTime p"
    "\<forall> p. firstfruits p \<longrightarrow> firstInRank p"
  shows "firstInTime christ \<and> firstInRank christ"
  using assms by blast

lemma being_raised_by_another_would_exclude_self_agency_on_an_exclusive_agent_rule:
  fixes father son :: "'p"
    and raises :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "raises father son"
    "father \<noteq> son"
    "\<forall> a b p. raises a p \<longrightarrow> raises b p \<longrightarrow> a = b"
  shows "\<not> raises son son"
  using assms by blast

lemma the_fathers_and_the_sons_shared_divine_power_allows_both_attributions_of_the_rising:
  fixes father son :: "'p"
    and power :: "'p \<Rightarrow> 'a"
    and raises :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "raises (power father) son"
    "power father = power son"
    "father \<noteq> son"
  shows "(raises (power father) son \<and> raises (power son) son) \<and> father \<noteq> son"
  using assms by metis

lemma merit_and_prayer_would_exclude_causation_if_they_were_asserted_under_the_same_respect:
  fixes humanity :: "'r"
    and asks merits causes :: "'r \<Rightarrow> bool"
  assumes "asks humanity"
    "merits humanity"
    "\<forall> r. asks r \<longrightarrow> merits r \<longrightarrow> \<not> causes r"
  shows "\<not> causes humanity"
  using assms by blast

lemma a_petition_made_as_human_does_not_exclude_efficacy_as_divine:
  fixes humanity divinity :: "'r"
    and asks raises :: "'r \<Rightarrow> bool"
  assumes "asks humanity \<and> \<not> raises humanity"
    "raises divinity"
  shows "(asks humanity \<and> raises divinity) \<and> humanity \<noteq> divinity"
  using assms by metis

lemma the_body_as_passive_subject_cannot_reunite_the_soul_by_its_own_created_capacity:
  fixes body :: "'p"
    and canReunite causesByNature :: "'p \<Rightarrow> bool"
  assumes "\<not> canReunite body"
    "\<forall> p. causesByNature p \<longrightarrow> canReunite p"
  shows "\<not> causesByNature body"
  using assms by blast

lemma divine_efficacy_and_the_limit_of_created_efficacy_can_be_assigned_to_the_same_reunion:
  fixes christ :: "'p"
    and divine created rises :: "'p \<Rightarrow> bool"
  assumes "divine christ"
    "\<not> created christ"
    "\<forall> p. divine p \<longrightarrow> rises p"
  shows "rises christ \<and> \<not> created christ"
  by (rule the_divine_power_of_the_same_person_reunites_the_created_soul_and_body[where christ=christ and canReuniteAsGod=divine and canReuniteByCreatureAlone=created and risesThroughDivinePower=rises, OF assms(1-3)])

lemma johns_figure_of_taking_life_back_can_be_read_as_a_claim_of_authority_over_resurrection:
  fixes son :: "'p"
    and canTakeLifeBack canRaise :: "'p \<Rightarrow> bool"
  assumes "canTakeLifeBack son"
    "\<forall> p. canTakeLifeBack p \<longrightarrow> canRaise p"
  shows "canRaise son"
  using assms by blast

end
