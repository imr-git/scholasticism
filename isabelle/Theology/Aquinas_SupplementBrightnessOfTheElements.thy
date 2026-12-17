theory Aquinas_SupplementBrightnessOfTheElements
  imports Aquinas_SupplementTheLightOfHeaven
begin

lemma the_analogy_from_the_heavens_to_the_elements_tracks_proper_qualities_only_under_a_specific_rule_of_renewal:
  fixes heat light :: "'kind"
    and proper intensified :: "'kind \<Rightarrow> bool"
  assumes "proper heat \<and> proper light"
    "\<forall> k. proper k \<longrightarrow> intensified k"
  shows "intensified heat \<and> intensified light"
  using assms by auto

lemma one_uniform_optical_requirement_would_exclude_air_and_earth_for_different_reasons:
  fixes air earth :: "'kind"
    and bright compact permeable :: "'kind \<Rightarrow> bool"
  assumes "\<not> compact air"
    "\<not> permeable earth"
    "\<forall> k. bright k \<longrightarrow> compact k \<and> permeable k"
  shows "\<not> bright air \<and> \<not> bright earth"
  using assms by auto

lemma darkness_in_one_region_refutes_universal_local_illumination_only:
  fixes prison :: "'kind"
    and earthly dark lit :: "'kind \<Rightarrow> bool"
  assumes "earthly prison \<and> dark prison"
    "\<forall> k. dark k \<longrightarrow> \<not> lit k"
  shows "\<not> (\<forall> k. earthly k \<longrightarrow> lit k)"
  using assms by auto

lemma enhanced_light_would_violate_a_thermal_limit_only_if_the_former_relation_between_light_and_heat_persists:
  fixes limit heat :: "nat"
    and brighter :: "bool"
  assumes "heat \<le> limit"
    "brighter \<longrightarrow> limit < heat"
  shows "\<not> brighter"
  using assms by auto

lemma raising_one_member_of_a_pair_alone_changes_the_old_equality_relation:
  fixes a b :: "nat"
  assumes "a = b"
  shows "a+1 \<noteq> b"
  using assms by simp

lemma a_common_mode_of_renewal_transfers_brightness_from_the_promised_new_heaven_to_the_promised_new_earth:
  fixes sky earth :: "'kind"
    and newState lit :: "'kind \<Rightarrow> bool"
  assumes "newState sky \<and> newState earth"
    "lit sky"
    "\<forall> x y. newState x \<longrightarrow> newState y \<longrightarrow> lit x \<longrightarrow> lit y"
  shows "lit earth"
  using assms(1,2) assms(3)[rule_format, where x=sky and y=earth] by blast

lemma service_as_the_ground_of_a_gift_can_apply_to_lower_and_higher_bodies_alike:
  fixes upper lower :: "'kind"
    and serves bright :: "'kind \<Rightarrow> bool"
  assumes "serves upper \<and> serves lower"
    "\<forall> k. serves k \<longrightarrow> bright k"
  shows "bright upper \<and> bright lower"
  using assms by auto

lemma the_element_whole_receives_brightness_from_a_glorified_constituent_only_under_a_part_to_whole_principle:
  fixes body part whole :: "'kind"
    and inBody inElement :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and bright :: "'kind \<Rightarrow> bool"
  assumes "inBody part body \<and> inElement part whole"
    "bright body"
    "\<forall> x y. inBody x y \<longrightarrow> bright y \<longrightarrow> bright x"
    "\<forall> x y. inElement x y \<longrightarrow> bright x \<longrightarrow> bright y"
  shows "bright whole"
  using assms(1,2) assms(3)[rule_format, where x=part and y=body] assms(4)[rule_format, where x=part and y=whole] by blast

lemma analogy_with_the_angels_transfers_perfection_only_in_the_respect_shared_by_upper_and_lower_bodies:
  fixes earth water air fire :: "'kind"
    and sharesLight perfected :: "'kind \<Rightarrow> bool"
  assumes "sharesLight earth \<and> sharesLight water \<and> sharesLight air \<and> sharesLight fire"
    "\<forall> k. sharesLight k \<longrightarrow> perfected k"
  shows "perfected earth \<and> perfected water \<and> perfected air \<and> perfected fire"
  using assms by auto

lemma vision_can_retain_delight_from_more_light_when_the_source_of_its_harm_is_absent:
  fixes eye :: "'kind"
    and weak suffers delights :: "'kind \<Rightarrow> bool"
  assumes "\<not> weak eye"
    "delights eye"
    "\<forall> k. suffers k \<longrightarrow> weak k"
  shows "delights eye \<and> \<not> suffers eye"
  using assms by auto

lemma the_optical_distinction_between_natural_emission_and_an_added_gift_applies_to_the_earths_surface:
  fixes earth :: "'kind"
    and fromParts permeable fromGlory luminous :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. fromParts k \<longrightarrow> permeable k"
    "\<not> permeable earth"
    "fromGlory earth"
    "\<forall> k. fromGlory k \<longrightarrow> luminous k"
  shows "\<not> fromParts earth \<and> luminous earth"
  using a_restriction_on_naturally_produced_light_does_not_exclude_brightness_from_another_cause[where body=earth and lightFromParts=fromParts and permeable=permeable and radianceFromGlory=fromGlory and luminous=luminous, OF assms] .

lemma surface_brightness_and_local_darkness_can_coexist_and_light_can_be_selective_by_object:
  fixes surface prison fire good :: "'kind"
    and lit visible :: "'kind \<Rightarrow> bool"
  assumes "lit surface \<and> \<not> lit prison"
    "visible fire \<and> \<not> visible good"
  shows "surface \<noteq> prison \<and> fire \<noteq> good"
  using assms by auto

lemma inalterability_blocks_an_increase_of_heat_without_blocking_a_gain_in_luminosity:
  fixes element :: "'kind"
    and luminous alterable heats :: "'kind \<Rightarrow> bool"
  assumes "luminous element \<and> \<not> alterable element"
    "\<forall> k. heats k \<longrightarrow> alterable k"
  shows "luminous element \<and> \<not> heats element"
  using assms by auto

lemma coordinated_improvement_can_preserve_order_and_the_intervals_between_elements:
  fixes lower upper increment :: "nat"
  shows "(lower + increment \<le> upper + increment \<longleftrightarrow> lower \<le> upper) \<and> ((upper + increment) - (lower + increment) = upper - lower)"
  by simp

end
