theory Aquinas_SupplementBrightnessAndVisibility
  imports Aquinas_SupplementTimeOfMotion
begin

lemma an_opaque_constituent_would_exclude_glorious_light_only_if_avicennas_natural_condition_governed_it:
  fixes bone :: "'kind"
    and bright transparent :: "'kind \<Rightarrow> bool"
  assumes "\<not> transparent bone"
    "\<forall> k. bright k \<longrightarrow> transparent k"
  shows "\<not> bright bone"
  using assms by auto

lemma visible_inner_structure_would_exclude_luminosity_if_every_luminous_body_hid_what_lies_behind_it:
  fixes person :: "'kind"
    and bright interiorHidden :: "'kind \<Rightarrow> bool"
  assumes "\<not> interiorHidden person"
    "\<forall> k. bright k \<longrightarrow> interiorHidden k"
  shows "\<not> bright person"
  using assms by auto

lemma preserving_colour_would_exclude_added_radiance_only_under_a_mutual_exclusion_rule:
  fixes body :: "'kind"
    and beautiful coloured bright :: "'kind \<Rightarrow> bool"
  assumes "beautiful body"
    "\<forall> k. beautiful k \<longrightarrow> coloured k"
    "\<forall> k. coloured k \<longrightarrow> \<not> bright k"
  shows "coloured body \<and> \<not> bright body"
  using assms by auto

lemma uniform_radiance_is_incompatible_with_different_responses_only_if_uniformity_is_required_of_the_gift:
  fixes eye hand :: "'kind"
    and level :: "'kind \<Rightarrow> nat"
    and hasGift :: "bool"
  assumes "level hand < level eye"
    "hasGift \<longrightarrow> level hand = level eye"
  shows "\<not> hasGift"
  using assms by arith

lemma the_scriptural_comparisons_specify_radiance_of_the_just_without_specifying_an_equal_degree:
  fixes witness :: "'person"
    and just likeSun radiates :: "'person \<Rightarrow> bool"
  assumes "just witness"
    "\<forall> p. just p \<longrightarrow> likeSun p"
    "\<forall> p. likeSun p \<longrightarrow> radiates p"
  shows "\<exists> p. just p \<and> radiates p"
  using assms by auto

lemma pauls_stellar_context_supports_the_radiance_reading_of_raised_in_glory:
  fixes saint :: "'person"
    and raisedGlorious comparedToStar luminous :: "'person \<Rightarrow> bool"
  assumes "raisedGlorious saint"
    "\<forall> x. raisedGlorious x \<longrightarrow> comparedToStar x"
    "\<forall> x. comparedToStar x \<longrightarrow> luminous x"
  shows "luminous saint"
  using assms by auto

lemma a_strict_order_from_merit_through_the_souls_glory_to_bodily_brightness_preserves_differences:
  fixes first second :: "'person"
    and merit soulGlory bodyLight :: "'person \<Rightarrow> nat"
  assumes "merit first < merit second"
    "\<forall> x y. merit x < merit y \<longrightarrow> soulGlory x < soulGlory y"
    "\<forall> x y. soulGlory x < soulGlory y \<longrightarrow> bodyLight x < bodyLight y"
  shows "soulGlory first < soulGlory second \<and> bodyLight first < bodyLight second"
  using assms(1) assms(2)[rule_format, of first second] assms(3)[rule_format, of first second] by blast

lemma the_recurrent_celestial_cause_is_unavailable_for_brightness_given_the_prior_compositional_argument:
  fixes celestial dominance celestialCause :: "bool"
  assumes "\<not> celestial"
    "celestialCause \<longrightarrow> dominance"
    "dominance \<longrightarrow> celestial"
  shows "\<not> celestialCause"
  using the_fifth_element_proposal_for_agility_inherits_the_constituent_objection_already_applied_to_subtlety[where celestial=celestial and dominance=dominance and naturalSource=celestialCause] assms by blast

lemma a_restriction_on_naturally_produced_light_does_not_exclude_brightness_from_another_cause:
  fixes body :: "'kind"
    and lightFromParts permeable radianceFromGlory luminous :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. lightFromParts k \<longrightarrow> permeable k"
    "\<not> permeable body"
    "radianceFromGlory body"
    "\<forall> k. radianceFromGlory k \<longrightarrow> luminous k"
  shows "\<not> lightFromParts body \<and> luminous body"
  using assms by auto

lemma light_from_a_different_cause_need_not_impose_the_opacity_attributed_to_dense_luminous_parts:
  fixes glass :: "'kind"
    and bright transparent denseCause :: "'kind \<Rightarrow> bool"
  assumes "bright glass \<and> transparent glass"
    "\<forall> k. denseCause k \<longrightarrow> \<not> transparent k"
  shows "(\<exists> k. bright k \<and> transparent k) \<and> \<not> denseCause glass"
  using assms by auto

lemma a_coloured_subject_can_retain_its_colour_under_added_illumination:
  fixes unlit lit :: "'kind"
    and colour illumination :: "'kind \<Rightarrow> nat"
  assumes "colour unlit = colour lit"
    "illumination unlit < illumination lit"
  shows "\<not> (\<forall> x y. colour x = colour y \<longrightarrow> illumination x = illumination y)"
  using assms by (metis less_irrefl)

lemma a_common_positive_source_can_give_unequal_brightness_to_parts_with_different_receptivities:
  fixes source low high :: "nat"
  assumes "0 < source"
    "low < high"
  shows "source * low < source * high"
  using assms by simp

lemma a_difference_of_source_excludes_visibility_only_if_it_makes_the_visible_quality_disproportionate_to_the_eye:
  fixes gloriousCause suitable visible :: "bool"
  assumes "gloriousCause"
    "gloriousCause \<longrightarrow> \<not> suitable"
    "visible \<longrightarrow> suitable"
  shows "\<not> visible"
  using assms by auto

lemma the_argument_from_the_solar_disk_requires_one_injury_threshold_for_every_mode_of_radiance:
  fixes threshold sun glory :: "nat"
  assumes "threshold < sun"
    "sun < glory"
  shows "threshold < glory"
  using assms by arith

lemma an_unseen_radiance_is_invisible_only_if_every_suitable_encounter_necessarily_manifests_it:
  fixes canBeSeen seenByDisciples eyeHealthy :: "bool"
  assumes "eyeHealthy"
    "\<not> seenByDisciples"
    "canBeSeen \<longrightarrow> eyeHealthy \<longrightarrow> seenByDisciples"
  shows "\<not> canBeSeen"
  using assms by auto

lemma the_transfiguration_gives_a_witness_to_visibility_without_permanent_inherence:
  fixes transfigured :: "'kind"
    and genuine permanent seenByOrdinary :: "'kind \<Rightarrow> bool"
  assumes "genuine transfigured"
    "\<not> permanent transfigured"
    "seenByOrdinary transfigured"
  shows "(\<exists> k. genuine k \<and> seenByOrdinary k) \<and> \<not> (\<forall> k. genuine k \<longrightarrow> permanent k)"
  using a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift[where appearance=transfigured and genuineGloriousLight=genuine and permanentlyInheres=permanent] assms by blast

lemma the_judgment_argument_requires_including_bodily_brightness_in_the_glory_seen_by_the_unjust:
  fixes witness :: "'person"
    and ordinary seesGlory seesRadiance :: "'person \<Rightarrow> bool"
  assumes "ordinary witness \<and> seesGlory witness"
    "\<forall> x. seesGlory x \<longrightarrow> seesRadiance x"
  shows "\<exists> x. ordinary x \<and> seesRadiance x"
  using assms by auto

lemma the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source:
  fixes natural glorious :: "'kind"
    and visibleQuality :: "'kind \<Rightarrow> nat"
    and canBeSeen :: "'kind \<Rightarrow> bool"
  assumes "visibleQuality glorious = visibleQuality natural"
    "canBeSeen natural"
    "\<forall> a b. visibleQuality a = visibleQuality b \<longrightarrow> canBeSeen a \<longrightarrow> canBeSeen b"
  shows "canBeSeen glorious"
  using assms(1,2) assms(3)[rule_format, of natural glorious] by simp

lemma shared_words_with_disjoint_extensions_fail_to_identify_the_promised_visible_quality:
  fixes animal star :: "'kind"
    and namedDog animalProperty :: "'kind \<Rightarrow> bool"
  assumes "namedDog animal \<and> namedDog star"
    "animalProperty animal \<and> \<not> animalProperty star"
  shows "\<not> (\<forall> x y. namedDog x \<longrightarrow> namedDog y \<longrightarrow> (animalProperty x \<longleftrightarrow> animalProperty y))"
  using assms by auto

lemma different_causes_and_one_visible_kind_can_leave_the_same_natural_capacity_for_sight:
  fixes natural glorious :: "'kind"
    and cause quality :: "'kind \<Rightarrow> nat"
    and visible :: "'kind \<Rightarrow> bool"
  assumes "cause natural \<noteq> cause glorious"
    "quality glorious = quality natural"
    "visible natural"
    "\<forall> a b. quality a = quality b \<longrightarrow> visible a \<longrightarrow> visible b"
  shows "cause natural \<noteq> cause glorious \<and> visible glorious"
  using the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source[where natural=natural and glorious=glorious and visibleQuality=quality and canBeSeen=visible] assms by blast

lemma intense_intentional_reception_can_delight_an_eye_without_the_thermal_action_associated_with_injury:
  fixes sun glory :: "'kind"
    and intensity :: "'kind \<Rightarrow> nat"
    and intentional delights overheats injures :: "'kind \<Rightarrow> bool"
  assumes "intensity sun < intensity glory"
    "injures sun"
    "intentional glory \<and> \<not> overheats glory"
    "\<forall> k. intentional k \<longrightarrow> delights k"
    "\<forall> k. injures k \<longrightarrow> overheats k"
  shows "delights glory \<and> \<not> injures glory \<and> \<not> (\<forall> x y. intensity x < intensity y \<longrightarrow> injures x \<longrightarrow> injures y)"
  using assms(1,2,3) assms(4)[rule_format, of glory] assms(5)[rule_format, of glory] by blast

lemma one_capacity_for_radiance_can_be_manifested_in_one_encounter_and_withheld_in_another:
  fixes shown withheld :: "'kind"
    and lightActs seen :: "'kind \<Rightarrow> bool"
  assumes "lightActs shown \<and> \<not> lightActs withheld"
    "\<forall> e. seen e \<longleftrightarrow> lightActs e"
  shows "seen shown \<and> \<not> seen withheld"
  using assms by auto

lemma general_luminosity_entails_necessary_manifestation_only_if_it_acts_at_every_encounter:
  fixes luminous :: "bool"
    and reached seen :: "'kind \<Rightarrow> bool"
  assumes "luminous"
    "\<forall> e. luminous \<longrightarrow> reached e"
    "\<forall> e. reached e \<longrightarrow> seen e"
  shows "\<forall> e. seen e"
  using assms by auto

lemma obstruction_identifies_a_body_only_if_its_colour_invariably_hides_what_is_behind_it:
  fixes body :: "'kind"
    and coloured hides detectable :: "'kind \<Rightarrow> bool"
  assumes "coloured body"
    "\<forall> k. coloured k \<longrightarrow> hides k"
    "\<forall> k. hides k \<longrightarrow> detectable k"
  shows "detectable body"
  using assms by auto

lemma parallel_inherence_of_size_and_colour_supports_the_objection_only_if_visibility_tracks_intrinsic_quality_alone:
  fixes a b :: "'kind"
    and colour :: "'kind \<Rightarrow> nat"
    and seen :: "'kind \<Rightarrow> bool"
  assumes "colour a = colour b"
    "\<forall> x y. colour x = colour y \<longrightarrow> (seen x \<longleftrightarrow> seen y)"
  shows "seen a \<longleftrightarrow> seen b"
  using assms(1) assms(2)[rule_format, of a b] by blast

lemma the_emmaus_disappearance_supplies_an_instance_against_perpetual_public_visibility:
  fixes emmaus :: "'kind"
    and risenEncounter seen :: "'kind \<Rightarrow> bool"
    and permanentlyVisibleForAll :: "bool"
  assumes "risenEncounter emmaus \<and> \<not> seen emmaus"
    "permanentlyVisibleForAll \<longrightarrow> (\<forall> e. risenEncounter e \<longrightarrow> seen e)"
  shows "\<not> permanentlyVisibleForAll"
  using assms by auto

lemma opposite_willed_displays_are_effective_under_complete_bodily_obedience:
  fixes showing concealed :: "'kind"
    and willShow manifests :: "'kind \<Rightarrow> bool"
  assumes "willShow showing \<and> \<not> willShow concealed"
    "\<forall> e. manifests e \<longleftrightarrow> willShow e"
  shows "manifests showing \<and> \<not> manifests concealed"
  using assms by auto

lemma constant_intrinsic_colour_and_voluntary_exterior_action_can_yield_different_visual_outcomes:
  fixes showing concealed :: "'kind"
    and colour :: "'kind \<Rightarrow> nat"
    and commands acts seen :: "'kind \<Rightarrow> bool"
  assumes "colour showing = colour concealed"
    "commands showing \<and> \<not> commands concealed"
    "\<forall> e. acts e \<longleftrightarrow> commands e"
    "\<forall> e. seen e \<longleftrightarrow> acts e"
  shows "colour showing = colour concealed \<and> seen showing \<and> \<not> seen concealed"
  using assms by blast

lemma the_source_of_radiance_is_compatible_with_withholding_its_display_as_in_the_preceding_reply:
  fixes showing concealed :: "'kind"
    and active seen :: "'kind \<Rightarrow> bool"
  assumes "active showing \<and> \<not> active concealed"
    "\<forall> e. seen e \<longleftrightarrow> active e"
  shows "(\<exists> e. seen e) \<and> \<not> (\<forall> e. seen e)"
  using one_capacity_for_radiance_can_be_manifested_in_one_encounter_and_withheld_in_another[where shown=showing and withheld=concealed and lightActs=active and seen=seen] assms by blast

lemma two_colours_competing_for_one_full_visual_presentation_can_be_distinguished_by_withholding_the_foregrounds_action:
  fixes first second :: "'kind"
    and front rear :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. front e \<longrightarrow> \<not> rear e"
    "front first"
    "rear second"
  shows "\<not> rear first \<and> \<not> front second"
  using assms by auto

lemma a_different_visibility_for_fixed_extent_does_not_imply_loss_of_an_intrinsic_visual_quality:
  fixes showing concealed :: "'kind"
    and visible :: "'kind \<Rightarrow> bool"
    and extent :: "'kind \<Rightarrow> nat"
  assumes "visible showing \<and> \<not> visible concealed"
    "extent showing = extent concealed"
  shows "\<not> (\<forall> x y. extent x = extent y \<longrightarrow> (visible x \<longleftrightarrow> visible y))"
  using a_change_in_the_effect_on_the_observer_need_not_change_the_bodys_own_measure[where first=showing and second=concealed and visible=visible and extent=extent] assms by blast

end
