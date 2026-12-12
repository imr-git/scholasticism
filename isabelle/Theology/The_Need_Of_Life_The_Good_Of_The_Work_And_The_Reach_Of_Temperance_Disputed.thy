theory The_Need_Of_Life_The_Good_Of_The_Work_And_The_Reach_Of_Temperance_Disputed
  imports Moral_Goodness The_Object_Of_Touch_The_Discernment_Of_Flavor_And_The_Enjoyment_Of_Harmony_Disputed
begin

lemma the_superiority_of_virtue_to_bodily_need_excludes_only_a_lower_good_as_the_virtues_ultimate_measure:
  fixes ultimateRule governsUse :: "'g \<Rightarrow> bool"
    and bodilyNeed :: "'g"
  assumes "\<not> ultimateRule bodilyNeed"
    "\<forall> g. governsUse g \<longrightarrow> ultimateRule g"
  shows "\<not> governsUse bodilyNeed"
  using assms by blast

lemma an_amount_exceeding_minimal_subsistence_can_still_fall_within_a_measure_for_living_suitably:
  fixes minimum amount fittingAllowance :: "nat"
  assumes "minimum < amount"
    "amount \<le> fittingAllowance"
  shows "\<not> (\<forall> n. minimum < n \<longrightarrow> fittingAllowance < n)"
  using assms by (meson not_less)

lemma a_health_related_purpose_would_guarantee_an_ordered_choice_only_if_other_requirements_never_applied:
  fixes servesHealth meetsDuty fitting :: "'a \<Rightarrow> bool"
    and useOfGood :: "'a"
  assumes "servesHealth useOfGood"
    "\<not> meetsDuty useOfGood"
    "\<forall> a. fitting a \<longrightarrow> meetsDuty a"
  shows "\<not> (\<forall> a. servesHealth a \<longrightarrow> fitting a)"
  using assms by blast

lemma augustines_measure_of_use_for_life_and_office_excludes_an_outlay_failing_the_due_relation_to_its_end:
  fixes exceedsDueNeed proportionate temperate :: "'a \<Rightarrow> bool"
    and useOfGood :: "'a"
  assumes "exceedsDueNeed useOfGood"
    "\<forall> a. exceedsDueNeed a \<longrightarrow> \<not> proportionate a"
    "\<forall> a. temperate a \<longrightarrow> proportionate a"
  shows "\<not> temperate useOfGood"
  by (rule what_is_for_a_need_is_measured_by_the_end_it_serves[where useOfGood=useOfGood and exceedsDueNeed=exceedsDueNeed and proportionateToEnd=proportionate and temperate=temperate]) (use assms in auto)+

lemma the_house_as_an_end_of_building_can_remain_the_same_while_the_builders_further_intentions_differ:
  fixes workOf endOf :: "'a \<Rightarrow> 'g"
    and material formal :: "'g \<Rightarrow> 's"
    and firstBuilder secondBuilder :: "'a"
  assumes "workOf firstBuilder = workOf secondBuilder"
    "formal (endOf firstBuilder) \<noteq> formal (endOf secondBuilder)"
  shows "material (workOf firstBuilder) = material (workOf secondBuilder) \<and> formal (endOf firstBuilder) \<noteq> formal (endOf secondBuilder)"
  by (rule inner_and_outer_specification[where x=firstBuilder and y=secondBuilder and object=workOf and endOf=endOf and material=material and formal=formal]) (use assms in auto)+

datatype relation_to_need = Necessary_For_Life | Necessary_For_Living_Well | Harmless_Extra | Harmful_Use
fun permitted_use :: "relation_to_need \<Rightarrow> bool \<Rightarrow> bool" where
  "permitted_use Necessary_For_Life occ = True" | "permitted_use Necessary_For_Living_Well occ = True"
| "permitted_use Harmless_Extra occ = occ" | "permitted_use Harmful_Use occ = False"

lemma strict_necessity_fitting_use_and_harm_are_distinct_cases_in_aquinas_account_of_pleasure: "permitted_use Harmless_Extra occ = occ \<and> (\<not> permitted_use Harmful_Use occ) \<and> permitted_use Necessary_For_Living_Well occ"
  by simp

lemma an_expenditure_fitting_for_health_can_exceed_a_persons_means_or_conflict_with_an_obligation:
  fixes suitableForHealth withinMeans fullyFitting :: "'a \<Rightarrow> bool"
    and expenditure :: "'a"
  assumes "suitableForHealth expenditure"
    "\<not> withinMeans expenditure"
    "\<forall> a. fullyFitting a \<longrightarrow> withinMeans a"
  shows "\<exists> a. suitableForHealth a \<and> \<not> fullyFitting a"
  using assms by blast

lemma a_distance_between_sensible_pleasures_and_reason_excludes_cardinal_status_only_if_principal_virtue_must_address_the_nearest_matter:
  fixes remoteMatter cardinal :: "'v \<Rightarrow> bool"
    and temperance :: "'v"
  assumes "remoteMatter temperance"
    "\<forall> v. cardinal v \<longrightarrow> \<not> remoteMatter v"
  shows "\<not> cardinal temperance"
  using assms by blast

lemma the_impetuosity_of_anger_in_proverbs_settles_priority_only_if_peak_impetus_alone_determines_difficulty:
  fixes greatestPeak highestRank :: "'v \<Rightarrow> bool"
    and meekness :: "'v"
  assumes "greatestPeak meekness"
    "\<forall> v. greatestPeak v \<longrightarrow> highestRank v"
  shows "highestRank meekness"
  using assms by blast

lemma a_higher_object_of_hope_establishes_priority_over_temperance_only_if_elevation_of_object_fixes_strength_of_appetitive_pull:
  fixes higherObject higherOffice :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and humility temperance :: "'v"
  assumes "higherObject humility temperance"
    "\<forall> v w. higherObject v w \<longrightarrow> higherOffice v w"
  shows "higherOffice humility temperance"
  using assms by blast

lemma gregorys_list_of_principal_virtues_can_be_explained_by_the_preeminent_exercise_of_moderation_in_temperance:
  fixes governsStrongPleasures preeminentModeration cardinal :: "'v \<Rightarrow> bool"
    and temperance :: "'v"
  assumes "governsStrongPleasures temperance"
    "\<forall> v. governsStrongPleasures v \<longrightarrow> preeminentModeration v"
    "\<forall> v. preeminentModeration v \<longrightarrow> cardinal v"
  shows "cardinal temperance"
  by (rule temperance_is_cardinal_by_moderation_in_a_preeminently_difficult_matter[where temperance=temperance and moderatesStrongNaturalPleasures=governsStrongPleasures and characteristicModeration=preeminentModeration and cardinal=cardinal]) (use assms in auto)+

lemma the_reach_of_reason_into_a_distant_appetite_can_exhibit_an_excellence_of_its_power:
  fixes remoteFromReason moderatedByReason showsReach exhibitsExcellence :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "remoteFromReason desire"
    "moderatedByReason desire"
    "\<forall> a. remoteFromReason a \<longrightarrow> moderatedByReason a \<longrightarrow> showsReach a"
    "\<forall> a. showsReach a \<longrightarrow> exhibitsExcellence a"
  shows "exhibitsExcellence desire"
  using assms by blast

lemma a_short_outburst_can_have_greater_peak_intensity_while_the_competing_desire_is_more_prolonged: "\<exists>(anger_peak::nat) (desire_peak::nat) (anger_duration::nat) (desire_duration::nat). desire_peak < anger_peak \<and> anger_duration < desire_duration"
  by (rule exI[of _ 5], rule exI[of _ 3], rule exI[of _ 1], rule exI[of _ 4], simp)

lemma hope_may_be_directed_to_a_higher_good_while_tactile_desire_moves_the_sensory_appetite_more_strongly:
  fixes higherObject strongerAttraction :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hope desire :: "'p"
  assumes "higherObject hope desire"
    "strongerAttraction desire hope"
    "\<forall> p q. strongerAttraction p q \<longrightarrow> \<not> strongerAttraction q p"
  shows "\<not> (\<forall> p q. higherObject p q \<longrightarrow> strongerAttraction p q)"
  using assms by blast

lemma ambroses_attribution_of_beauty_to_temperance_implies_absolute_supremacy_only_if_every_eminent_attribution_tracks_the_good_produced:
  fixes eminentByBeauty greatest :: "'v \<Rightarrow> bool"
    and temperance :: "'v"
  assumes "eminentByBeauty temperance"
    "\<forall> v. eminentByBeauty v \<longrightarrow> greatest v"
  shows "greatest temperance"
  using assms by blast

lemma the_comparison_with_justice_by_difficulty_requires_the_same_extra_ordering_rule_as_the_earlier_argument_for_fortitude:
  fixes harderMatter greaterVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and temperance justice :: "'v"
  assumes "harderMatter temperance justice"
    "\<forall> v w. harderMatter v w \<longrightarrow> greaterVirtue v w"
  shows "greaterVirtue temperance justice"
  by (rule the_greatest_difficulty_selects_the_greatest_virtue_only_under_a_difficulty_based_ranking[where courage=temperance and other=justice and harderMatter=harderMatter and greaterVirtue=greaterVirtue]) (use assms in auto)+

lemma a_more_frequent_occasion_for_moderation_yields_a_higher_rank_only_if_frequency_tracks_common_benefit:
  fixes moreFrequent servesWiderGood rankedHigher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and temperance fortitude :: "'v"
  assumes "moreFrequent temperance fortitude"
    "\<forall> v w. moreFrequent v w \<longrightarrow> servesWiderGood v w"
    "\<forall> v w. servesWiderGood v w \<longrightarrow> rankedHigher v w"
  shows "rankedHigher temperance fortitude"
  using assms by blast

lemma aristotles_public_usefulness_standard_gives_justice_priority_in_the_respect_by_which_it_serves_others:
  fixes moreImmediatelyCommon priorByGood :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice temperance :: "'v"
  assumes "moreImmediatelyCommon justice temperance"
    "\<forall> v w. moreImmediatelyCommon v w \<longrightarrow> priorByGood v w"
  shows "priorByGood justice temperance"
  by (rule the_more_immediate_relation_to_common_good_supplies_a_priority_of_justice[where justice=justice and temperance=temperance and moreImmediatelyCommon=moreImmediatelyCommon and higherOnThisGround=priorByGood]) (use assms in auto)+

lemma the_great_disorder_a_virtue_wards_off_cannot_by_itself_rank_its_positive_good_above_every_other:
  fixes removesGreaterDisorder producesGreaterGood :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and temperance justice :: "'v"
  assumes "removesGreaterDisorder temperance justice"
    "producesGreaterGood justice temperance"
    "\<forall> v w. producesGreaterGood v w \<longrightarrow> \<not> producesGreaterGood w v"
  shows "\<not> (\<forall> v w. removesGreaterDisorder v w \<longrightarrow> producesGreaterGood v w)"
  using assms by blast

lemma difficulty_and_the_dignity_of_the_good_can_rank_temperance_and_justice_in_different_orders:
  fixes harder better :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and temperance justice :: "'v"
  assumes "harder temperance justice"
    "better justice temperance"
    "\<forall> v w. better v w \<longrightarrow> \<not> better w v"
  shows "\<not> (\<forall> v w. harder v w \<longrightarrow> better v w)"
  by (rule different_rankings_by_good_and_by_difficulty_make_difficulty_alone_insufficient_to_order_the_virtues[where courage=temperance and justice=justice and harder=harder and better=better]) (use assms in auto)+

lemma the_number_of_occasions_and_the_number_of_people_served_can_order_two_acts_differently: "\<exists>(first_frequency::nat) (second_frequency::nat) (first_reach::nat) (second_reach::nat). second_frequency < first_frequency \<and> first_reach < second_reach"
  by (rule exI[of _ 7], rule exI[of _ 1], rule exI[of _ 1], rule exI[of _ 8], simp)

end
