theory Growth_And_Perfect_Charity_Disputed
  imports Subject_Gift_And_Intensity_Disputed
begin

lemma the_argument_from_bodily_growth_needs_to_transfer_addition_to_intensive_quantity:
  fixes growsByAddition :: "'q \<Rightarrow> bool"
    and bodily intensive :: "'q"
  assumes "growsByAddition bodily"
    "growsByAddition bodily \<longrightarrow> growsByAddition intensive"
  shows "growsByAddition intensive"
  using assms by blast

lemma the_second_candle_argument_needs_the_spiritual_analogue_of_an_additional_light_source:
  fixes hasSecondSource brighterByAddition :: "'c \<Rightarrow> bool"
    and room soul :: "'c"
  assumes "hasSecondSource room"
    "hasSecondSource room \<longrightarrow> hasSecondSource soul"
    "\<forall> c. hasSecondSource c \<longrightarrow> brighterByAddition c"
  shows "brighterByAddition soul"
  using assms by blast

lemma divine_agency_in_the_first_gift_and_in_growth_yields_novelty_of_form_only_if_the_effect_is_the_same_kind:
  fixes divineAction addsNewForm :: "'a \<Rightarrow> bool"
    and firstGift increase :: "'a"
  assumes "divineAction firstGift \<and> addsNewForm firstGift"
    "divineAction increase"
    "\<forall> x y. divineAction x \<longrightarrow> divineAction y \<longrightarrow> addsNewForm x \<longrightarrow> addsNewForm y"
  shows "addsNewForm increase"
  using assms by blast

lemma simplicity_blocks_increase_by_merely_adding_a_second_simple_form_on_the_physicists_premise:
  fixes simple additiveIncrease :: "'f \<Rightarrow> bool"
    and charity :: "'f"
  assumes "simple charity"
    "\<forall> f. simple f \<longrightarrow> \<not> additiveIncrease f"
  shows "\<not> additiveIncrease charity"
  using assms by blast

lemma a_knower_can_gain_certainty_while_the_set_of_known_propositions_stays_fixed:
  fixes knows :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and moreCertain :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and old newState :: "'s"
  assumes "\<forall> p. knows newState p \<longrightarrow> knows old p"
    "moreCertain newState old"
  shows "moreCertain newState old \<and> \<not> (\<exists> p. knows newState p \<and> \<not> knows old p)"
  using assms by blast

lemma one_source_of_charity_precludes_the_second_distinct_illuminant_needed_for_the_candle_analogy:
  fixes illuminatesCharity :: "'s \<Rightarrow> bool"
    and source :: "'s"
  assumes "\<forall> s. illuminatesCharity s \<longrightarrow> s = source"
  shows "\<not> (\<exists> x y. illuminatesCharity x \<and> illuminatesCharity y \<and> x \<noteq> y)"
  using assms by metis

lemma growth_of_an_existing_form_excludes_the_new_form_posited_by_an_addition_model:
  fixes formOf :: "'s \<Rightarrow> 'f"
    and addsDistinctForm :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "formOf earlier = formOf later"
    "\<forall> x y. addsDistinctForm x y \<longrightarrow> formOf x \<noteq> formOf y"
  shows "\<not> addsDistinctForm earlier later"
  using assms by (rule one_form_can_be_more_intensely_possessed_without_a_second_form)

lemma meriting_a_greater_end_implies_an_immediate_lesser_effect_only_if_the_timing_is_transferred:
  fixes meritsEternalLife meritsIncrease increasesNow :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. meritsEternalLife a \<longrightarrow> meritsIncrease a"
    "\<forall> a. meritsIncrease a \<longrightarrow> increasesNow a"
  shows "\<forall> a. meritsEternalLife a \<longrightarrow> increasesNow a"
  using assms by blast

lemma the_analogy_with_acquired_virtue_establishes_contribution_before_it_establishes_completion:
  fixes contributesToAcquisition contributesToIncrease immediatelyIncreases :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. contributesToAcquisition a \<longrightarrow> contributesToIncrease a"
    "\<forall> a. contributesToIncrease a \<longrightarrow> immediatelyIncreases a"
  shows "\<forall> a. contributesToAcquisition a \<longrightarrow> immediatelyIncreases a"
  using assms by blast

lemma gregorys_contrast_between_standing_still_and_going_back_requires_a_further_premise_to_prove_immediate_increase:
  fixes recedes progresses increasesNow :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> recedes act"
    "\<forall> a. \<not> recedes a \<longrightarrow> progresses a"
    "\<forall> a. progresses a \<longrightarrow> increasesNow a"
  shows "increasesNow act"
  using assms by blast

lemma the_proportionality_principle_excludes_a_greater_immediate_effect_of_a_lukewarm_act_taken_alone:
  fixes sufficientForGrowth increasesByItself :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> sufficientForGrowth act"
    "\<forall> a. increasesByItself a \<longrightarrow> sufficientForGrowth a"
  shows "\<not> increasesByItself act"
  using assms by blast

lemma meriting_an_increase_is_compatible_with_its_being_received_at_a_later_time:
  fixes meritsIncrease increasesNow :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "meritsIncrease act"
    "\<not> increasesNow act"
  shows "\<not> (\<forall> a. meritsIncrease a \<longrightarrow> increasesNow a)"
  using assms by blast

lemma several_contributions_can_prepare_an_effect_completed_only_at_a_later_step:
  fixes start :: nat
  shows "start < start + 1 \<and> \<not> (start + 2 \<le> start + 1) \<and> (start + 2 \<le> (start + 1) + 1)"
  by simp

lemma progress_through_preparation_need_not_be_an_immediate_increase:
  fixes prepares increasesNow :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prepares act"
    "\<not> increasesNow act"
  shows "\<not> (\<forall> a. prepares a \<longrightarrow> increasesNow a)"
  using assms by (rule disposition_to_growth_can_precede_an_actual_increase)

lemma an_end_for_growth_imposes_a_highest_earthly_degree_only_if_the_end_belongs_to_the_present_state:
  fixes terminus attainedOnWay greatestOnWay :: "'d \<Rightarrow> bool"
    and endDegree :: "'d"
  assumes "terminus endDegree"
    "attainedOnWay endDegree"
    "\<forall> d. terminus d \<longrightarrow> attainedOnWay d \<longrightarrow> greatestOnWay d"
  shows "\<exists> d. attainedOnWay d \<and> greatestOnWay d"
  using assms by blast

lemma the_finite_capacity_objection_requires_a_single_bound_that_persists_as_the_subject_changes:
  fixes degree capacity :: "'s \<Rightarrow> 'd"
    and below :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and ceiling :: "'d"
  assumes "\<forall> s. below (degree s) (capacity s)"
    "\<forall> s. below (capacity s) ceiling"
    "\<forall> x y z. below x y \<longrightarrow> below y z \<longrightarrow> below x z"
  shows "\<forall> s. below (degree s) ceiling"
  using assms by blast

lemma repeated_steps_of_one_unit_reach_any_finite_target_on_the_same_natural_number_scale:
  "\<exists>steps::nat. 0 + steps = target"
  by simp

lemma the_gloss_on_philippians_excludes_the_claim_that_some_attained_earthly_degree_admits_no_further_growth:
  fixes attained :: "'d \<Rightarrow> bool"
    and greater :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "\<forall> d. attained d \<longrightarrow> (\<exists> e. attained e \<and> greater e d)"
  shows "\<not> (\<exists> d. attained d \<and> (\<forall> e. attained e \<longrightarrow> \<not> greater e d))"
proof (rule the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree[where attained=attained and greater=greater])
  fix d
  assume "attained d"
  then show "\<exists>e. attained e \<and> greater e d" using assms by blast
qed

lemma the_existence_of_a_later_end_does_not_make_that_end_a_stage_reached_on_the_way:
  fixes isEnd onEarthlyWay :: "'s \<Rightarrow> bool"
    and beatitude :: "'s"
  assumes "isEnd beatitude"
    "\<not> onEarthlyWay beatitude"
  shows "\<not> (\<forall> s. isEnd s \<longrightarrow> onEarthlyWay s)"
  using assms by blast

lemma an_expanding_finite_capacity_has_no_fixed_last_attained_degree_in_a_successor_model:
  "\<not> (\<exists>d::nat. \<forall>e::nat. \<not> d < e)"
proof -
  have step: "\<And>d::nat. True \<Longrightarrow> \<exists>e::nat. True \<and> d < e" by (metis lessI)
  note no_last = the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree
    [where attained="\<lambda>_::nat. True" and greater="\<lambda>e d::nat. d < e", OF step]
  from no_last show ?thesis by simp
qed

datatype charity_mode = OnWay nat | InGlory nat

lemma increasing_a_degree_within_one_mode_does_not_by_arithmetic_alone_change_the_mode:
  "OnWay (earthly + further) \<noteq> InGlory heavenly"
  by simp

lemma failure_of_perfection_in_paul_would_exclude_every_earthly_case_if_paul_were_an_exhaustive_test:
  fixes earthly perfect :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "\<not> perfect paul"
    "\<forall> p. earthly p \<longrightarrow> perfect p \<longrightarrow> perfect paul"
  shows "\<forall> p. earthly p \<longrightarrow> \<not> perfect p"
  using assms by blast

lemma the_absence_of_all_disordered_desire_imposes_a_stronger_condition_on_perfection_than_earthly_life_satisfies:
  fixes livesHere hasDisorderedDesire perfect :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. livesHere p \<longrightarrow> hasDisorderedDesire p"
    "\<forall> p. perfect p \<longrightarrow> \<not> hasDisorderedDesire p"
  shows "\<forall> p. livesHere p \<longrightarrow> \<not> perfect p"
  using assms by blast

lemma possible_further_growth_excludes_perfection_if_perfection_means_no_further_growth:
  fixes onTheWay canIncrease unqualifiedlyPerfect :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. onTheWay s \<longrightarrow> canIncrease s"
    "\<forall> s. unqualifiedlyPerfect s \<longrightarrow> \<not> canIncrease s"
  shows "\<forall> s. onTheWay s \<longrightarrow> \<not> unqualifiedlyPerfect s"
  using assms by blast

lemma augustines_test_of_mature_charity_can_be_met_in_pauls_earthly_desire_to_be_with_christ:
  fixes livesHere longsToBeWithChrist matureLove :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "livesHere paul"
    "longsToBeWithChrist paul"
    "\<forall> p. longsToBeWithChrist p \<longrightarrow> matureLove p"
  shows "\<exists> p. livesHere p \<and> matureLove p"
  using assms by blast

lemma being_a_perfect_wayfarer_is_consistent_with_not_having_arrived_at_the_goal:
  fixes perfectAsPilgrim hasArrived :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "perfectAsPilgrim paul"
    "\<not> hasArrived paul"
  shows "\<not> (\<forall> p. perfectAsPilgrim p \<longrightarrow> hasArrived p)"
  using assms by blast

lemma an_obstacle_to_a_particular_act_need_not_destroy_the_habit_already_present:
  fixes retainsCharity actImpeded lostHabit :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "retainsCharity pilgrim"
    "actImpeded pilgrim"
    "\<forall> p. lostHabit p \<longrightarrow> \<not> retainsCharity p"
  shows "\<not> (\<forall> p. actImpeded p \<longrightarrow> lostHabit p)"
  using assms by blast

lemma relative_perfection_on_the_way_can_coexist_with_room_to_grow:
  fixes perfectForWay hasFurtherDegree :: "'s \<Rightarrow> bool"
    and mature :: "'s"
  assumes "perfectForWay mature"
    "hasFurtherDegree mature"
  shows "\<not> (\<forall> s. perfectForWay s \<longrightarrow> \<not> hasFurtherDegree s)"
  using assms by blast

end
