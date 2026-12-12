theory Aquinas_SupplementSubtletyAndDimension
  imports Aquinas_SupplementObjectsOfSense Aquinas_Genesis
begin

lemma exceeding_every_natural_rarity_would_place_a_glorious_body_beyond_air_if_the_gift_were_rarefaction:
  fixes glorious air naturalMaximum :: "nat"
  assumes "air \<le> naturalMaximum"
    "naturalMaximum < glorious"
  shows "air < glorious"
  using assms by arith

lemma moderation_in_elemental_qualities_restricts_subtlety_only_under_the_elemental_reading:
  fixes subtlety :: "'kind"
    and elemental :: "'kind \<Rightarrow> bool"
    and now later :: "'kind \<Rightarrow> nat"
  assumes "elemental subtlety"
    "\<forall> k. elemental k \<longrightarrow> later k \<le> now k"
  shows "\<not> now subtlety < later subtlety"
  using assms(2)[rule_format, of subtlety] assms(1) by arith

lemma an_unchanged_amount_of_material_in_an_unchanged_volume_gives_an_unchanged_density_comparison:
  fixes oldMatter newMatter oldVolume newVolume :: "nat"
  assumes "newMatter = oldMatter"
    "newVolume = oldVolume"
  shows "\<not> newMatter * oldVolume < oldMatter * newVolume"
  using assms by simp

lemma pauls_spiritual_body_can_receive_a_spiritual_predication_through_its_relation_to_spirit:
  fixes body :: "'kind"
    and spiritual likeSpirit participates :: "'kind \<Rightarrow> bool"
  assumes "spiritual body"
    "\<forall> k. spiritual k \<longrightarrow> likeSpirit k"
    "\<forall> k. likeSpirit k \<longrightarrow> participates k"
  shows "likeSpirit body \<and> participates body"
  using assms by auto

lemma maximal_nobility_forbids_a_strictly_subtler_rival_if_greater_subtlety_strictly_increases_nobility:
  fixes body :: "'kind"
    and subtle noble :: "'kind \<Rightarrow> nat"
  assumes "\<forall> x. noble x \<le> noble body"
    "\<forall> x y. subtle x < subtle y \<longrightarrow> noble x < noble y"
  shows "\<forall> x. \<not> subtle body < subtle x"
  proof
  fix x
  show "\<not> subtle body < subtle x" using assms(1)[rule_format, of x] assms(2)[rule_format, of body x] by arith
qed

definition fitsCrossSection :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fitsCrossSection l w d aw ad \<longleftrightarrow> w \<le> aw \<and> d \<le> ad"

lemma a_common_cross_section_allows_different_lengths_under_the_articles_geometric_example:
  fixes firstLength secondLength width depth openingWidth openingDepth :: "nat"
  assumes "width \<le> openingWidth \<and> depth \<le> openingDepth"
    "firstLength < secondLength"
  shows "fitsCrossSection firstLength width depth openingWidth openingDepth \<and> fitsCrossSection secondLength width depth openingWidth openingDepth \<and> firstLength \<noteq> secondLength"
  using assms by (auto simp: fitsCrossSection_def)

lemma the_absence_of_shared_matter_excludes_a_substantial_conversion_under_the_sources_conversion_principle:
  fixes body spirit :: "'kind"
    and sharedMatter convertible :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> sharedMatter body spirit"
    "\<forall> x y. convertible x y \<longrightarrow> sharedMatter x y"
  shows "\<not> convertible body spirit"
  using assms by auto

lemma elimination_of_the_body_would_fail_the_human_composite_condition_for_resurrection:
  fixes returnsHuman retainsBody converted :: "bool"
  assumes "returnsHuman \<longrightarrow> retainsBody"
    "converted \<longrightarrow> \<not> retainsBody"
  shows "\<not> (returnsHuman \<and> converted)"
  using assms by auto

lemma the_same_literal_conversion_rule_for_both_of_pauls_adjectives_yields_an_unaccepted_conversion_into_soul:
  fixes animalBody uniformReading convertedToSoul :: "bool"
  assumes "animalBody"
    "uniformReading \<longrightarrow> animalBody \<longrightarrow> convertedToSoul"
    "\<not> convertedToSoul"
  shows "\<not> uniformReading"
  using assms by auto

lemma the_palpable_flesh_of_the_exemplar_conflicts_with_the_windlike_condition:
  fixes christ :: "'kind"
    and risen fleshed windlike :: "'kind \<Rightarrow> bool"
  assumes "risen christ \<and> fleshed christ"
    "\<forall> x. windlike x \<longrightarrow> \<not> fleshed x"
  shows "\<not> (\<forall> x. risen x \<longrightarrow> windlike x)"
  using assms by auto

lemma the_earlier_exclusion_of_a_celestial_constituent_also_blocks_a_celestial_source_of_subtlety:
  fixes celestial dominant sourceOfGift :: "bool"
  assumes "\<not> celestial"
    "sourceOfGift \<longrightarrow> dominant"
    "dominant \<longrightarrow> celestial"
  shows "\<not> sourceOfGift"
  using the_fifth_body_explanation_requires_a_constituent_excluded_by_the_authors_account_of_human_composition[where celestialConstituent=celestial and governsElements=dominant and naturalExplanation=sourceOfGift] assms by blast

lemma increasing_celestial_matter_at_fixed_total_requires_a_decrease_in_elemental_matter:
  fixes oldCelestial newCelestial oldElements newElements :: "nat"
  assumes "oldCelestial < newCelestial"
    "oldCelestial + oldElements = newCelestial + newElements"
  shows "newElements < oldElements"
  using assms by arith

lemma spiritual_subjection_as_to_being_precedes_the_souls_use_of_the_body_as_mover:
  fixes body :: "'kind"
    and actsAsInstrument formedBySoul corporeal :: "'kind \<Rightarrow> bool"
  assumes "actsAsInstrument body"
    "\<forall> x. actsAsInstrument x \<longrightarrow> formedBySoul x"
    "\<forall> x. formedBySoul x \<longrightarrow> corporeal x"
  shows "formedBySoul body \<and> corporeal body"
  using assms by auto

lemma unchanged_physical_density_does_not_imply_unchanged_perfection_under_the_form:
  fixes first later :: "nat"
    and density formalPerfection :: "nat \<Rightarrow> nat"
  assumes "density first = density later"
    "formalPerfection first < formalPerfection later"
  shows "\<not> (\<forall> x y. density x = density y \<longrightarrow> formalPerfection x = formalPerfection y)"
  using assms by (metis less_irrefl)

lemma the_closed_doors_example_requires_an_attribution_of_the_miracle_to_an_intrinsic_gift:
  fixes christ :: "'kind"
    and passes hasPower :: "'kind \<Rightarrow> bool"
  assumes "passes christ"
    "passes christ \<longrightarrow> hasPower christ"
    "\<forall> x. hasPower christ \<longrightarrow> hasPower x"
  shows "\<forall> x. hasPower x"
  using assms by auto

lemma the_comparison_with_solar_rays_depends_on_classifying_the_ray_as_a_body:
  fixes ray glorious :: "'kind"
    and body canShare :: "'kind \<Rightarrow> bool"
    and noble :: "'kind \<Rightarrow> nat"
  assumes "body ray \<and> canShare ray"
    "noble ray \<le> noble glorious"
    "\<forall> x y. body x \<longrightarrow> canShare x \<longrightarrow> noble x \<le> noble y \<longrightarrow> canShare y"
  shows "canShare glorious"
  using assms by auto

lemma ascending_past_an_indivisible_sphere_requires_more_than_the_absence_of_a_natural_route:
  fixes ascends divides intrinsicPassage :: "bool"
  assumes "ascends"
    "ascends \<longrightarrow> divides \<or> intrinsicPassage"
    "\<not> divides"
  shows "intrinsicPassage"
  using assms by auto

lemma freedom_from_imprisonment_yields_intrinsic_passage_only_if_a_natural_barrier_can_otherwise_confine:
  fixes barrier lacksPower confined :: "bool"
  assumes "barrier"
    "barrier \<longrightarrow> lacksPower \<longrightarrow> confined"
    "\<not> confined"
  shows "\<not> lacksPower"
  using assms by auto

lemma sharing_a_boundary_does_not_by_itself_give_a_shared_interior_point:
  fixes left joint right x :: "nat"
  assumes "left \<le> x \<and> x \<le> joint"
    "joint \<le> x \<and> x \<le> right"
  shows "x = joint"
  using assms by arith

lemma individuating_by_place_would_make_bodily_colocation_incompatible_with_numerical_distinction:
  fixes first second :: "'kind"
    and site :: "'kind \<Rightarrow> nat"
    and body :: "'kind \<Rightarrow> bool"
  assumes "body first \<and> body second"
    "\<forall> a b. body a \<longrightarrow> body b \<longrightarrow> site a = site b \<longrightarrow> a = b"
    "first \<noteq> second"
  shows "site first \<noteq> site second"
  using assms by auto

lemma the_angelic_argument_is_conditional_on_a_disputed_account_of_individuation_by_place:
  fixes angelicRequirement bodilyRequirement distinct colocal :: "bool"
  assumes "angelicRequirement"
    "angelicRequirement \<longrightarrow> bodilyRequirement"
    "bodilyRequirement \<longrightarrow> distinct \<longrightarrow> \<not> colocal"
  shows "distinct \<longrightarrow> \<not> colocal"
  using assms by auto

lemma a_sensible_body_still_fills_its_place_after_the_defect_in_its_subjection_to_form_is_removed:
  fixes body :: "'kind"
    and palpable sensible :: "'kind \<Rightarrow> bool"
    and emptyPlace :: "bool"
  assumes "palpable body"
    "\<forall> x. palpable x \<longrightarrow> sensible x"
    "emptyPlace \<longrightarrow> (\<forall> x. \<not> sensible x)"
  shows "sensible body \<and> \<not> emptyPlace"
  using assms by auto

lemma absence_of_filling_does_not_entail_absence_of_spatial_exclusion_if_separated_dimensions_supply_a_counterexample:
  fixes dimension :: "'kind"
    and fills distinguishesSites :: "'kind \<Rightarrow> bool"
  assumes "\<not> fills dimension \<and> distinguishesSites dimension"
  shows "\<not> (\<forall> k. \<not> fills k \<longrightarrow> \<not> distinguishesSites k)"
  using assms by auto

lemma placing_two_positive_lengths_end_to_end_gives_strictly_more_length_than_identifying_their_positions:
  fixes first nextLength :: "nat"
  assumes "0 < nextLength"
  shows "first < first + nextLength \<and> first + nextLength \<noteq> first"
  using assms by arith

lemma preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety:
  fixes intrinsicPower keepsDimension ordinarySharing divineAssistance passage :: "bool"
  assumes "keepsDimension"
    "keepsDimension \<longrightarrow> \<not> ordinarySharing"
    "intrinsicPower \<longrightarrow> ordinarySharing"
    "divineAssistance \<and> (divineAssistance \<longrightarrow> passage)"
  shows "\<not> intrinsicPower \<and> passage"
  using assms by auto

lemma miraculous_passage_despite_ordinary_exclusion_does_not_make_it_an_intrinsic_effect_of_the_body:
  fixes intrinsicPower keepsDimension ordinarySharing divineAssistance passage :: "bool"
  assumes "keepsDimension"
    "keepsDimension \<longrightarrow> \<not> ordinarySharing"
    "intrinsicPower \<longrightarrow> ordinarySharing"
    "divineAssistance \<and> (divineAssistance \<longrightarrow> passage)"
  shows "passage \<and> \<not> intrinsicPower"
  using preservation_of_dimensional_exclusion_does_not_assign_an_extraordinary_colocation_to_the_gift_of_subtlety[where keepsDimension=keepsDimension and ordinarySharing=ordinarySharing and intrinsicPower=intrinsicPower and divineAssistance=divineAssistance and passage=passage] assms by blast

lemma the_treatment_of_light_in_the_first_part_rules_out_the_solar_ray_as_the_required_second_body:
  fixes light air :: "'person"
    and region :: "'kind"
    and occupies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and body :: "'person \<Rightarrow> bool"
  assumes "body air"
    "light \<noteq> air"
    "occupies light region \<and> occupies air region"
    "\<forall> a b r. body a \<longrightarrow> body b \<longrightarrow> occupies a r \<longrightarrow> occupies b r \<longrightarrow> a = b"
  shows "body air \<and> \<not> body light"
  using light_and_air_in_a_common_place[where light=light and air=air and region=region and occupies=occupies and body=body] assms by blast

lemma divine_assistance_supplies_a_route_through_an_undivided_heaven_without_intrinsic_interpenetration:
  fixes sphereDivided aided crosses intrinsic :: "bool"
  assumes "\<not> sphereDivided"
    "aided \<and> (aided \<longrightarrow> crosses)"
    "\<not> intrinsic"
  shows "crosses \<and> \<not> (sphereDivided \<or> intrinsic)"
  using assms by auto

lemma an_available_divine_means_of_exit_blocks_confinement_without_supposing_a_natural_passage:
  fixes willExit aid exit confined :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. willExit k \<longrightarrow> aid k"
    "\<forall> k. aid k \<longrightarrow> exit k"
    "\<forall> k. confined k \<longrightarrow> \<not> exit k"
  shows "\<forall> k. willExit k \<longrightarrow> \<not> confined k"
  using assms by auto

lemma distinct_adjacent_bodies_can_have_one_common_boundary_without_sharing_their_interiors:
  fixes left joint right :: "nat"
  assumes "left < joint \<and> joint < right"
  shows "(left \<le> joint \<and> joint \<le> right) \<and> (\<forall> x. (left \<le> x \<and> x < joint) \<longrightarrow> \<not> (joint \<le> x \<and> x \<le> right))"
  proof -
    have border: "left \<le> joint \<and> joint \<le> right" using assms by arith
    have interior: "\<not> (joint \<le> x \<and> x \<le> right)" if hx: "left \<le> x \<and> x < joint" for x
    proof
      assume h: "joint \<le> x \<and> x \<le> right"
      have atEdge: "x = joint" using sharing_a_boundary_does_not_by_itself_give_a_shared_interior_point[where left=left and joint=joint and right=right and x=x] hx h by auto
      with hx show False by simp
    qed
    with border show ?thesis by blast
  qed

end
