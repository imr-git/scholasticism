theory Aquinas_SupplementExtentAndTouch
  imports Aquinas_SupplementPlaceAndIndividuation
begin

lemma whole_sacramental_presence_under_different_portions_does_not_itself_supply_a_local_size_rule:
  fixes smallHost largeHost :: "'kind"
    and christ :: "'person"
    and presentUnder :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> h. presentUnder christ h"
    "smallHost \<noteq> largeHost"
  shows "\<exists> who. presentUnder who smallHost \<and> presentUnder who largeHost \<and> smallHost \<noteq> largeHost"
  using presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents[where first=smallHost and second=largeHost and body=christ and presentUnder=presentUnder] assms by blast

lemma repeated_overlap_would_make_the_small_region_suffice_only_if_all_constituent_parts_could_overlap:
  fixes first second :: "'kind"
    and inSmall :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. inSmall k"
    "first \<noteq> second"
  shows "inSmall first \<and> inSmall second \<and> first \<noteq> second"
  using assms by auto

lemma a_power_over_visibility_reaches_size_only_if_the_two_relations_are_controlled_in_the_same_way:
  fixes visibility extent :: "'kind"
    and controlled :: "'kind \<Rightarrow> bool"
  assumes "controlled visibility"
    "controlled visibility \<longrightarrow> controlled extent"
  shows "controlled extent"
  using assms by auto

lemma the_aristotelian_equality_of_bodily_and_local_extent_applies_to_a_locally_situated_body:
  fixes body :: "'kind"
    and situated :: "'kind \<Rightarrow> bool"
    and extent placeMeasure :: "'kind \<Rightarrow> nat"
  assumes "situated body"
    "\<forall> x. situated x \<longrightarrow> placeMeasure x = extent x"
  shows "placeMeasure body = extent body"
  using assms by auto

lemma one_and_the_same_dimensional_measure_cannot_be_strictly_larger_than_itself:
  fixes body place :: "nat"
  assumes "place = body"
  shows "\<not> body < place \<and> \<not> place < body"
  using assms by arith

lemma moving_intrinsic_quantity_below_its_old_value_is_incompatible_with_its_preservation:
  fixes oldSize newSize :: "nat"
    and intrinsicChange :: "bool"
  assumes "\<not> intrinsicChange"
    "newSize \<noteq> oldSize \<longrightarrow> intrinsicChange"
  shows "newSize = oldSize \<and> \<not> newSize < oldSize"
  using assms by auto

lemma a_fixed_separation_of_bodily_extremes_gives_a_lower_bound_on_every_containing_interval:
  fixes start finish innerLeft innerRight extent :: "nat"
  assumes "innerLeft + extent = innerRight"
    "start \<le> innerLeft \<and> innerRight \<le> finish"
  shows "extent \<le> finish - start \<and> ((start = innerLeft \<and> finish = innerRight) \<longrightarrow> finish - start = extent)"
  using assms by arith

lemma nonlocal_sacramental_presence_supplies_no_instance_of_a_locally_shrunken_body:
  fixes christ :: "'kind"
    and species localSite ownSize :: "'kind \<Rightarrow> bool"
  assumes "species christ"
    "\<forall> k. species k \<longrightarrow> \<not> ownSize k"
    "\<forall> k. localSite k \<longrightarrow> ownSize k"
  shows "\<not> (species christ \<and> localSite christ)"
  using sacramental_presence_cannot_supply_the_counterexample_of_a_second_local_site[where christ=christ and underSpecies=species and locallyCircumscribed=localSite and throughOwnDimensions=ownSize] assms by blast

lemma a_container_shorter_than_the_required_separation_cannot_hold_both_ends_of_that_body:
  fixes start finish innerLeft innerRight extent :: "nat"
  assumes "innerLeft + extent = innerRight"
    "finish - start < extent"
  shows "\<not> (start \<le> innerLeft \<and> innerRight \<le> finish)"
  using a_fixed_separation_of_bodily_extremes_gives_a_lower_bound_on_every_containing_interval[where start=start and finish=finish and innerLeft=innerLeft and innerRight=innerRight and extent=extent] assms by auto

lemma a_change_in_the_effect_on_the_observer_need_not_change_the_bodys_own_measure:
  fixes first second :: "'kind"
    and visible :: "'kind \<Rightarrow> bool"
    and extent :: "'kind \<Rightarrow> nat"
  assumes "visible first \<and> \<not> visible second"
    "extent first = extent second"
  shows "\<not> (\<forall> x y. extent x = extent y \<longrightarrow> (visible x \<longleftrightarrow> visible y))"
  using assms by auto

lemma gregorys_link_between_palpability_and_corruptibility_would_exclude_all_palpable_glorious_bodies_if_unrestricted:
  fixes body :: "'kind"
    and palpable corruptible :: "'kind \<Rightarrow> bool"
  assumes "\<not> corruptible body"
    "\<forall> x. palpable x \<longrightarrow> corruptible x"
  shows "\<not> palpable body"
  using assms by auto

lemma a_failure_of_resistance_at_every_encounter_would_exclude_palpability:
  fixes body :: "'kind"
    and tangibleResistance palpable :: "'kind \<Rightarrow> bool"
  assumes "\<not> tangibleResistance body"
    "\<forall> x. palpable x \<longrightarrow> tangibleResistance x"
  shows "\<not> palpable body"
  using assms by auto

lemma absence_of_all_tactile_excess_would_remove_palpability_if_every_tangible_quality_required_such_excess:
  fixes body :: "'kind"
    and excess tangible palpable :: "'kind \<Rightarrow> bool"
  assumes "\<not> excess body"
    "\<forall> x. tangible x \<longrightarrow> excess x"
    "\<forall> x. palpable x \<longrightarrow> tangible x"
  shows "\<not> palpable body"
  using assms by auto

lemma the_palpable_risen_christ_is_a_counterexample_to_an_unrestricted_rule_of_impalpability:
  fixes christ :: "'kind"
    and risen palpable :: "'kind \<Rightarrow> bool"
  assumes "risen christ \<and> palpable christ"
  shows "\<not> (\<forall> k. risen k \<longrightarrow> \<not> palpable k)"
  using assms by auto

lemma the_attributed_eutychian_claim_excludes_a_palpable_risen_witness:
  fixes christ :: "'kind"
    and risen palpable :: "'kind \<Rightarrow> bool"
  assumes "risen christ \<and> palpable christ"
  shows "\<not> (\<forall> k. risen k \<longrightarrow> \<not> palpable k)"
  using the_palpable_risen_christ_is_a_counterexample_to_an_unrestricted_rule_of_impalpability[where christ=christ and risen=risen and palpable=palpable] assms by blast

lemma tangibility_and_resistance_characterize_palpability_while_air_shows_the_converse_from_tangibility_fails:
  fixes air :: "'kind"
    and palpable tangible resists :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. palpable k \<longleftrightarrow> tangible k \<and> resists k"
    "tangible air \<and> \<not> resists air"
  shows "(\<forall> k. palpable k \<longrightarrow> tangible k) \<and> \<not> (\<forall> k. tangible k \<longrightarrow> palpable k)"
  using assms by blast

lemma one_body_can_afford_palpation_in_one_encounter_and_no_resistance_in_another:
  fixes touchEncounter passageEncounter :: "'kind"
    and tactile resists palpable :: "'kind \<Rightarrow> bool"
  assumes "tactile touchEncounter \<and> resists touchEncounter"
    "\<not> resists passageEncounter"
    "\<forall> e. palpable e \<longleftrightarrow> tactile e \<and> resists e"
  shows "palpable touchEncounter \<and> \<not> palpable passageEncounter \<and> touchEncounter \<noteq> passageEncounter"
  using assms(1,2) assms(3)[rule_format, of touchEncounter] assms(3)[rule_format, of passageEncounter] by auto

lemma palpability_by_nature_and_incorruptibility_by_glory_can_belong_to_one_subject:
  fixes body :: "'kind"
    and palpable vulnerableInNature actuallyCorruptible :: "'kind \<Rightarrow> bool"
  assumes "palpable body \<and> (palpable body \<longrightarrow> vulnerableInNature body)"
    "\<not> actuallyCorruptible body"
  shows "vulnerableInNature body \<and> \<not> (\<forall> k. palpable k \<longrightarrow> actuallyCorruptible k)"
  using assms by auto

lemma one_possible_nonresisting_passage_is_compatible_with_an_available_act_of_palpation:
  fixes touching passing :: "'kind"
    and tactile resists palpable :: "'kind \<Rightarrow> bool"
  assumes "tactile touching \<and> resists touching"
    "\<not> resists passing"
    "\<forall> e. palpable e \<longleftrightarrow> tactile e \<and> resists e"
  shows "(\<exists> e. \<not> palpable e) \<and> (\<exists> e. palpable e)"
  using one_body_can_afford_palpation_in_one_encounter_and_no_resistance_in_another[where touchEncounter=touching and passageEncounter=passing and tactile=tactile and resists=resists and palpable=palpable] assms by blast

lemma distinct_part_specific_optima_need_not_be_the_same_arithmetic_midpoint:
  fixes first second midpoint :: "nat"
  assumes "first \<noteq> second"
  shows "\<not> (first = midpoint \<and> second = midpoint)"
  using assms by auto

end
