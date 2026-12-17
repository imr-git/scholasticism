theory Aquinas_SupplementKinshipPathsAndDegrees
  imports Aquinas_SupplementOrdersAndPriorMarriage
begin

lemma an_unrestricted_ancestry_witness_would_make_every_pair_kin_under_the_objections_adamic_descent_premise:
  fixes adam :: "'e"
    and descends :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> p. descends p adam)"
  shows "(\<forall> p q. (\<exists> ancestor. descends p ancestor \<and> descends q ancestor))"
  using assms by blast

lemma species_identity_and_numerical_distinction_are_equally_present_in_a_kin_pair_and_an_unrelated_pair:
  fixes sibling stranger subject :: "'e"
    and species :: "'e \<Rightarrow> 'f"
    and kin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "species sibling = species subject \<and> species stranger = species subject"
      "kin subject sibling \<and> \<not> kin subject stranger"
  shows "species sibling = species stranger \<and> \<not> ((\<forall> x. species x = species subject \<longrightarrow> kin subject x))"
  using assms by auto

lemma a_material_origin_criterion_would_attach_the_bond_to_the_material_source_under_the_objectors_theory_of_generation:
  fixes food eater contribution :: "'e"
    and materialFrom generates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and inheritedBond :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "materialFrom contribution food"
      "generates eater contribution"
      "\<not> inheritedBond contribution food"
  shows "generates eater contribution \<and> \<not> ((\<forall> x y. materialFrom x y \<longrightarrow> inheritedBond x y))"
  using assms by blast

lemma the_naming_proposal_depends_on_treating_the_word_chosen_in_a_scriptural_description_as_the_proper_name_of_a_relation:
  fixes flesh :: "'e"
    and usedByLaban preferredTerm :: "'e \<Rightarrow> bool"
  assumes "usedByLaban flesh"
      "(\<forall> x. usedByLaban x \<longrightarrow> preferredTerm x)"
  shows "preferredTerm flesh"
  using assms by blast

lemma extending_the_animals_case_to_human_kinship_requires_generation_alone_to_determine_the_kind_of_bond:
  fixes human animal :: "'e"
    and bodilyGeneration friendshipBond :: "'e \<Rightarrow> bool"
  assumes "bodilyGeneration human \<and> bodilyGeneration animal"
      "\<not> friendshipBond animal"
      "(\<forall> x y. bodilyGeneration x \<longrightarrow> bodilyGeneration y \<longrightarrow> friendshipBond x \<longrightarrow> friendshipBond y)"
  shows "\<not> friendshipBond human"
  using assms by blast

definition retained_individual_influence :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "retained_individual_influence initial depth = initial - depth"
lemma a_finite_decreasing_measure_can_distinguish_proximate_and_remote_common_ancestors:
  fixes initial near far :: nat
  assumes "near < initial" "initial \<le> far"
  shows "0 < retained_individual_influence initial near \<and> retained_individual_influence initial far = 0"
  using assms unfolding retained_individual_influence_def by arith

lemma a_shared_individual_trait_can_relationally_distinguish_kin_even_among_members_of_one_species:
  fixes child grandfather stranger :: "'e"
    and trait :: "'e \<Rightarrow> 'f"
  assumes "trait child = trait grandfather"
      "trait stranger \<noteq> trait grandfather"
  shows "trait child \<noteq> trait stranger"
  using assms by auto

lemma formal_assimilation_can_reverse_the_material_provenance_comparison:
  fixes coal wood fire :: "'e"
    and presentForm matterOrigin :: "'e \<Rightarrow> 'f"
  assumes "presentForm coal = presentForm fire"
      "matterOrigin coal = matterOrigin wood"
      "presentForm coal \<noteq> presentForm wood"
  shows "presentForm coal = presentForm fire \<and> matterOrigin coal = matterOrigin wood \<and> \<not> ((\<forall> x y. matterOrigin x = matterOrigin y \<longrightarrow> presentForm x = presentForm y))"
  using assms by blast

lemma a_name_taken_from_the_proximate_material_can_coexist_with_the_scriptural_description_of_what_that_material_can_become:
  fixes blood flesh :: "'e"
    and proximateMaterial potentialProduct :: "'e \<Rightarrow> bool"
    and fittingName scripturalDescription :: "'e \<Rightarrow> bool"
  assumes "proximateMaterial blood \<and> potentialProduct flesh"
      "(\<forall> x. proximateMaterial x \<longrightarrow> fittingName x)"
      "(\<forall> x. potentialProduct x \<longrightarrow> scripturalDescription x)"
  shows "fittingName blood \<and> scripturalDescription flesh"
  using assms by blast

lemma a_permanently_shared_original_substance_cannot_alone_explain_a_kinship_relation_that_sometimes_ceases_to_count:
  fixes remote :: "'e"
    and sharesFirstOrigin countsAsCloseKin :: "'e \<Rightarrow> bool"
  assumes "sharesFirstOrigin remote"
      "\<not> countsAsCloseKin remote"
  shows "\<not> ((\<forall> x. sharesFirstOrigin x \<longrightarrow> countsAsCloseKin x))"
  using assms by blast

lemma identifying_every_kinship_relation_with_a_line_would_make_distinguishing_the_two_concepts_impossible:
  fixes line kinship :: "'e"
    and distinguishes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "line = kinship"
      "(\<forall> x. \<not> distinguishes x x)"
  shows "\<not> distinguishes kinship line"
  using assms by blast

lemma a_direction_in_the_definition_common_to_every_line_cannot_serve_as_the_distinguishing_orientation_of_one_line:
  fixes collateral :: "'e"
    and involvesDescent descendsFromSubject :: "'e \<Rightarrow> bool"
  assumes "involvesDescent collateral"
      "\<not> descendsFromSubject collateral"
  shows "\<not> ((\<forall> x. involvesDescent x \<longrightarrow> descendsFromSubject x))"
  using assms by blast

lemma two_terminating_points_entail_a_single_degree_only_if_every_line_is_a_single_step:
  fixes line :: "'e"
    and hasTwoEndpoints :: "'e \<Rightarrow> bool"
    and degree :: "'e \<Rightarrow> nat"
  assumes "hasTwoEndpoints line"
      "(\<forall> x. hasTwoEndpoints x \<longrightarrow> degree x = 1)"
  shows "degree line = 1"
  using assms by blast

lemma a_degree_would_exclude_kinship_if_every_positive_distance_were_opposed_to_proximity:
  fixes pair :: "'e"
    and degree :: "'e \<Rightarrow> nat"
    and closeKin :: "'e \<Rightarrow> bool"
  assumes "0 < degree pair"
      "(\<forall> x. 0 < degree x \<longrightarrow> \<not> closeKin x)"
  shows "\<not> closeKin pair"
  using assms by blast

lemma a_shared_degree_cannot_measure_every_respect_of_closeness_when_the_intensities_differ:
  fixes greatUncle descendant :: "'e"
    and degree intensity :: "'e \<Rightarrow> nat"
  assumes "degree greatUncle = degree descendant"
      "intensity greatUncle \<noteq> intensity descendant"
  shows "\<not> ((\<forall> x y. degree x = degree y \<longrightarrow> intensity x = intensity y))"
  using assms by blast

lemma the_objectors_argument_from_an_added_person_compares_branches_from_the_root:
  fixes father uncle :: "'e"
    and distanceFromRoot :: "'e \<Rightarrow> nat"
  assumes "distanceFromRoot father = 1 \<and> distanceFromRoot uncle = 1"
  shows "distanceFromRoot father = distanceFromRoot uncle"
  using assms by auto

lemma different_distances_to_a_root_do_not_have_the_symmetry_one_expects_of_a_mutual_degree:
  fixes left right :: "'e"
    and fromRoot :: "'e \<Rightarrow> nat"
  assumes "fromRoot left = 3 \<and> fromRoot right = 4"
  shows "fromRoot left \<noteq> fromRoot right"
  using assms by auto

datatype genealogical_path = UpLine nat | DownLine nat | CollateralLine nat nat
fun reverse_genealogical_path :: "genealogical_path \<Rightarrow> genealogical_path" where
  "reverse_genealogical_path (UpLine n) = DownLine n" |
  "reverse_genealogical_path (DownLine n) = UpLine n" |
  "reverse_genealogical_path (CollateralLine l r) = CollateralLine r l"
fun civil_path_degree :: "genealogical_path \<Rightarrow> nat" where
  "civil_path_degree (UpLine n) = Suc n" |
  "civil_path_degree (DownLine n) = Suc n" |
  "civil_path_degree (CollateralLine l r) = Suc l + Suc r"
fun canonical_path_degree :: "genealogical_path \<Rightarrow> nat" where
  "canonical_path_degree (UpLine n) = Suc n" |
  "canonical_path_degree (DownLine n) = Suc n" |
  "canonical_path_degree (CollateralLine l r) = max (Suc l) (Suc r)"

lemma degrees_of_direct_and_collateral_paths_follow_the_civil_sum_and_the_canonical_longer_branch:
 " (\<forall>p. civil_path_degree (reverse_genealogical_path p) = civil_path_degree p \<and>
   canonical_path_degree (reverse_genealogical_path p) = canonical_path_degree p) \<and>
   civil_path_degree (CollateralLine 0 0) = 2 \<and> canonical_path_degree (CollateralLine 0 0) = 1 \<and>
   civil_path_degree (CollateralLine 1 1) = 4 \<and> canonical_path_degree (CollateralLine 1 1) = 2 \<and>
   canonical_path_degree (CollateralLine 0 1) = 2"
proof -
  have sym: "civil_path_degree (reverse_genealogical_path p) = civil_path_degree p \<and>
      canonical_path_degree (reverse_genealogical_path p) = canonical_path_degree p" for p
    by (cases p) (simp_all add: add.commute max.commute)
  show ?thesis using sym by simp
qed

lemma the_same_kinship_relation_can_be_instantiated_in_two_oppositely_ordered_lists:
  fixes parent child :: "'e"
    and kin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "kin parent child"
      "parent \<noteq> child"
      "(\<forall> x y. kin x y \<longrightarrow> kin y x)"
  shows "kin parent child \<and> kin child parent \<and> parent \<noteq> child"
  using assms by blast

lemma collateral_descent_from_a_root_does_not_make_either_relative_a_descendant_of_the_other:
  fixes root left right :: "'e"
    and descendedFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "descendedFrom left root \<and> descendedFrom right root"
      "\<not> descendedFrom left right \<and> \<not> descendedFrom right left"
  shows "((\<exists> r. descendedFrom left r \<and> descendedFrom right r)) \<and> \<not> (descendedFrom left right \<or> descendedFrom right left)"
  using assms by blast

lemma an_ordered_series_can_contain_a_positive_number_of_steps_between_its_endpoints_exceeding_one:
  fixes n :: "nat"
  assumes "0 < n"
  shows "1 < n + 1"
  using assms by arith

lemma a_positive_distance_within_a_finite_limit_is_neither_identity_nor_excessive_remoteness:
  fixes distance limit :: "nat"
  assumes "0 < distance"
      "distance \<le> limit"
  shows "distance \<noteq> 0 \<and> \<not> limit < distance"
  using assms by arith

lemma coincidence_of_canonical_degrees_does_not_make_the_father_and_brother_identical_in_the_texts_intensive_order:
  fixes father brother :: "'e"
    and intensity :: "'e \<Rightarrow> nat"
  assumes "intensity brother < intensity father"
  shows "intensity father \<noteq> intensity brother"
  using assms by arith

lemma a_father_and_an_uncle_are_equally_far_from_their_father_but_occupy_different_degrees_from_the_child:
 "canonical_path_degree (UpLine 0) = 1 \<and> canonical_path_degree (CollateralLine 1 0) = 2 \<and>
  canonical_path_degree (UpLine 0) < canonical_path_degree (CollateralLine 1 0)"
 by simp

lemma the_longer_branch_determines_a_mutual_degree_that_bounds_either_unequal_distance_to_the_root:
 "Suc l \<le> canonical_path_degree (CollateralLine l r) \<and>
  Suc r \<le> canonical_path_degree (CollateralLine l r) \<and>
  canonical_path_degree (CollateralLine l r) = canonical_path_degree (CollateralLine r l)"
 by (simp add: max.commute)

end
