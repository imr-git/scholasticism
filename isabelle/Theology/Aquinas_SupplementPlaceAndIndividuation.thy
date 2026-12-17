theory Aquinas_SupplementPlaceAndIndividuation
  imports Aquinas_SupplementSubtletyAndDimension Aquinas_TertiaEucharisticAccidents
begin

lemma two_identifications_with_one_dimensional_token_force_identity_under_the_objections_individuation_rule:
  fixes first second :: "'person"
    and placeDimension :: "'kind"
    and own :: "'person \<Rightarrow> 'kind"
  assumes "own first = placeDimension"
    "own second = placeDimension"
    "\<forall> x y. own x = own y \<longrightarrow> x = y"
  shows "first = second"
  using assms(1,2) assms(3)[rule_format, of first second] by simp

lemma uniqueness_of_a_geometric_segment_reaches_material_lines_only_if_the_endpoint_map_is_injective_on_them:
  fixes first second :: "'person"
    and endpoints :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> x y. endpoints x = endpoints y \<longrightarrow> x = y"
  shows "\<not> (endpoints first = endpoints second \<and> first \<noteq> second)"
  using assms by blast

lemma failure_of_a_proper_place_follows_only_if_no_bounding_surface_can_be_designated:
  fixes small :: "'kind"
    and marked hasProperPlace :: "'kind \<Rightarrow> bool"
  assumes "\<not> marked small"
    "\<forall> b. hasProperPlace b \<longrightarrow> marked b"
  shows "\<not> hasProperPlace small"
  using assms by auto

lemma transferring_impossibility_from_bilocation_to_colocation_requires_a_symmetry_principle:
  fixes bilocation colocation :: "bool"
  assumes "\<not> bilocation"
    "colocation \<longrightarrow> bilocation"
  shows "\<not> colocation"
  using assms by auto

lemma an_unbroken_enclosure_and_a_passage_within_it_supply_the_nativity_argument_only_with_the_route_premise:
  fixes intact passage coincides :: "bool"
  assumes "intact \<and> passage"
    "intact \<longrightarrow> passage \<longrightarrow> coincides"
  shows "coincides"
  using assms by auto

lemma the_closed_doors_account_furnishes_the_same_modal_witness_under_its_reading_of_the_route:
  fixes event :: "'kind"
    and shut appears sharesSite :: "'kind \<Rightarrow> bool"
  assumes "shut event \<and> appears event"
    "\<forall> e. shut e \<longrightarrow> appears e \<longrightarrow> sharesSite e"
  shows "\<exists> e. sharesSite e"
  using assms by auto

lemma preservation_of_being_without_its_ordinary_secondary_support_has_the_eucharistic_example_as_a_witness:
  fixes species :: "'kind"
    and sustained hasBeing inheres :: "'kind \<Rightarrow> bool"
  assumes "sustained species"
    "\<forall> k. sustained k \<longrightarrow> hasBeing k"
    "\<not> inheres species"
  shows "(\<exists> k. hasBeing k \<and> \<not> inheres k) \<and> \<not> (\<forall> k. hasBeing k \<longrightarrow> inheres k)"
  using preservation_by_a_first_cause_need_not_require_the_ordinary_secondary_subject[where species=species and speciallySustained=sustained and hasBeing=hasBeing and inheresInBread=inheres] assms by blast

definition subjectAtSite :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "subjectAtSite subject site = (subject, site)"
definition siteOfOccurrence :: "nat \<times> nat \<Rightarrow> nat" where
  "siteOfOccurrence occurrence = snd occurrence"

lemma distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position:
  fixes a b site :: "nat"
  assumes "a \<noteq> b"
  shows "subjectAtSite a site \<noteq> subjectAtSite b site \<and> siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site)"
  using assms by (simp add: subjectAtSite_def siteOfOccurrence_def)

lemma congruence_with_one_measure_gives_equal_extents_without_identifying_the_material_subjects:
  fixes a b site :: "nat"
  assumes "a \<noteq> b"
  shows "siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site) \<and> subjectAtSite a site \<noteq> subjectAtSite b site"
  using distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position[of a b site] assms by blast

definition materialMark :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> (nat \<times> nat)" where
  "materialMark c a b = (c,a,b)"
definition geometricTrace :: "nat \<times> (nat \<times> nat) \<Rightarrow> nat \<times> nat" where
  "geometricTrace m = snd m"

lemma one_geometric_trace_can_have_two_material_carriers_without_two_different_geometric_segments:
  fixes first second startPoint endPoint :: "nat"
  assumes "first \<noteq> second"
  shows "geometricTrace (materialMark first startPoint endPoint) = geometricTrace (materialMark second startPoint endPoint) \<and> materialMark first startPoint endPoint \<noteq> materialMark second startPoint endPoint"
  using assms by (simp add: materialMark_def geometricTrace_def)

lemma contact_with_the_smaller_bodys_limits_can_mark_a_proper_boundary_in_the_larger:
  fixes small large :: "'kind"
    and boundsByContact proper :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "boundsByContact large small"
    "\<forall> l s. boundsByContact l s \<longrightarrow> proper l s"
  shows "\<exists> l. proper l small"
  using assms by auto

lemma a_single_valued_site_for_each_body_is_compatible_with_two_distinct_bodies_at_one_site:
  fixes a b site otherSite :: "nat"
  assumes "a \<noteq> b"
    "site \<noteq> otherSite"
  shows "subjectAtSite a site \<noteq> subjectAtSite b site \<and> siteOfOccurrence (subjectAtSite a site) = siteOfOccurrence (subjectAtSite b site) \<and> \<not> (siteOfOccurrence (subjectAtSite a site) = site \<and> siteOfOccurrence (subjectAtSite a site) = otherSite)"
  using distinct_preserved_subjects_can_share_a_site_in_a_model_that_separates_subject_from_position[of a b site] assms by auto

lemma sacramental_presence_cannot_supply_the_counterexample_of_a_second_local_site:
  fixes christ :: "'kind"
    and underSpecies locallyCircumscribed throughOwnDimensions :: "'kind \<Rightarrow> bool"
  assumes "underSpecies christ"
    "\<forall> k. underSpecies k \<longrightarrow> \<not> throughOwnDimensions k"
    "\<forall> k. locallyCircumscribed k \<longrightarrow> throughOwnDimensions k"
  shows "underSpecies christ \<and> \<not> locallyCircumscribed christ"
  using substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription[where body=christ and underForeignDimensions=underSpecies and locallyCircumscribed=locallyCircumscribed and throughOwnDimensions=throughOwnDimensions] assms by blast

lemma the_resistance_argument_needs_a_threshold_rule_linking_easier_passage_to_actual_colocation:
  fixes lesserResistance greaterResistance force :: "nat"
  assumes "lesserResistance \<le> greaterResistance"
    "greaterResistance \<le> force"
  shows "lesserResistance \<le> force"
  using assms by arith

lemma ranking_two_glorious_bodies_does_not_alone_establish_the_premise_that_their_sites_can_coincide:
  fixes higher lower :: "nat"
    and crossing :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "lower < higher"
    "\<forall> a b. b < a \<longrightarrow> crossing a b"
  shows "crossing higher lower"
  using assms by auto

lemma the_heavens_example_requires_the_same_sense_of_glorified_for_the_sky_and_for_a_saint:
  fixes heaven saint :: "'kind"
    and partakes endowed :: "'kind \<Rightarrow> bool"
    and sharesSite :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "partakes heaven \<and> sharesSite saint heaven"
    "\<forall> k. partakes k \<longrightarrow> endowed k"
    "endowed saint"
  shows "\<exists> a b. endowed a \<and> endowed b \<and> sharesSite a b"
  using assms by auto

lemma the_contrarys_comparison_with_angels_requires_a_common_location_rule:
  fixes first second :: "'kind"
    and likeSpirit :: "'kind \<Rightarrow> bool"
    and shares :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "likeSpirit first \<and> likeSpirit second"
    "\<forall> a b. likeSpirit a \<longrightarrow> likeSpirit b \<longrightarrow> \<not> shares a b"
  shows "\<not> shares first second"
  using assms by auto

lemma the_dignity_argument_depends_on_counting_penetration_as_a_defect:
  fixes first :: "'kind"
    and shared penetrated undignified :: "'kind \<Rightarrow> bool"
  assumes "\<not> undignified first"
    "\<forall> k. shared k \<longrightarrow> penetrated k"
    "\<forall> k. penetrated k \<longrightarrow> undignified k"
  shows "\<not> shared first"
  using assms by auto

lemma the_possibility_of_colocation_by_divine_power_does_not_imply_its_actual_occurrence_between_the_blessed:
  fixes possible actual preservesOrder willsConflict :: "bool"
  assumes "possible"
    "preservesOrder"
    "actual \<longrightarrow> \<not> preservesOrder"
    "\<not> willsConflict"
    "actual \<longrightarrow> willsConflict"
  shows "possible \<and> (preservesOrder \<and> \<not> actual) \<and> (\<not> willsConflict \<and> \<not> actual)"
  using assms by auto

lemma a_divine_cause_for_passing_an_ordinary_body_leaves_the_objections_intrinsic_premise_false:
  fixes intrinsicPower keepsDimension ordinarySharing divineAssistance passage :: "bool"
  assumes "keepsDimension"
    "keepsDimension \<longrightarrow> \<not> ordinarySharing"
    "intrinsicPower \<longrightarrow> ordinarySharing"
    "divineAssistance \<and> (divineAssistance \<longrightarrow> passage)"
  shows "\<not> intrinsicPower \<and> passage"
  using preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety[where keepsDimension=keepsDimension and ordinarySharing=ordinarySharing and intrinsicPower=intrinsicPower and divineAssistance=divineAssistance and passage=passage] assms by blast

lemma comparing_two_degrees_does_not_restore_the_intrinsic_premise_rejected_in_the_first_reply:
  fixes lower higher :: "nat"
    and intrinsicPower keepsDimension ordinarySharing divineAssistance passage :: "bool"
  assumes "lower < higher"
    "keepsDimension"
    "keepsDimension \<longrightarrow> \<not> ordinarySharing"
    "intrinsicPower \<longrightarrow> ordinarySharing"
    "divineAssistance \<and> (divineAssistance \<longrightarrow> passage)"
  shows "lower < higher \<and> \<not> intrinsicPower"
  using a_divine_cause_for_passing_an_ordinary_body_leaves_the_objections_intrinsic_premise_false[where keepsDimension=keepsDimension and ordinarySharing=ordinarySharing and intrinsicPower=intrinsicPower and divineAssistance=divineAssistance and passage=passage] assms by blast

lemma the_renewed_sky_can_participate_in_glory_without_the_gifts_of_a_glorified_human_body:
  fixes sky :: "'kind"
    and participates humanGift :: "'kind \<Rightarrow> bool"
  assumes "participates sky \<and> \<not> humanGift sky"
  shows "\<not> (\<forall> k. participates k \<longrightarrow> humanGift k)"
  using assms by auto

end
