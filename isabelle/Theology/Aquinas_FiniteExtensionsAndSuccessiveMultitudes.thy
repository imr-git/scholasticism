theory Aquinas_FiniteExtensionsAndSuccessiveMultitudes
  imports Aquinas_BoundsOfFormAndBeing
begin

lemma treating_the_geometric_assumption_as_a_witness_transfers_the_line_from_the_proof_to_existence:
  fixes assumed completeMagnitude :: "'kind \<Rightarrow> bool"
  assumes "\<exists> line. assumed line"
    "\<forall> k. assumed k \<longrightarrow> completeMagnitude k"
  shows "\<exists> k. completeMagnitude k"
  using assms by auto

lemma a_generic_permission_yields_an_instance_only_if_some_species_admits_it:
  fixes genusAllows :: "bool"
    and admits actual :: "'kind \<Rightarrow> bool"
  assumes "genusAllows"
    "genusAllows \<longrightarrow> (\<exists> k. admits k)"
    "\<forall> k. admits k \<longrightarrow> actual k"
  shows "\<exists> k. actual k"
  using assms by auto

lemma an_unbounded_sequence_of_divisions_gives_unbounded_addition_only_under_the_transfer_between_opposites:
  fixes division addition :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. division n"
    "\<forall> n. division n \<longrightarrow> addition n"
  shows "\<forall> n. addition (n + 1)"
  using assms by auto

lemma unlimited_duration_of_motion_implies_an_unlimited_path_only_with_a_bound_on_time_from_path_size:
  fixes bound :: "nat"
    and attained :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. attained n"
  shows "\<exists> n. attained n \<and> bound < n"
  by (intro exI[of _ "Suc bound"]) (simp add: assms)

lemma a_bounding_surface_excludes_an_unbounded_body_under_the_historical_definition:
  fixes body bounded :: "'kind \<Rightarrow> bool"
    and frontier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. body k \<longrightarrow> (\<exists> s. frontier s k)"
    "\<forall> s k. frontier s k \<longrightarrow> bounded k"
  shows "\<forall> k. body k \<longrightarrow> bounded k"
  using assms by auto

lemma an_infinite_natural_body_with_neither_kind_of_natural_motion_contradicts_the_stated_physics:
  fixes natural unbounded rectilinear circular :: "bool"
  assumes "natural \<longrightarrow> rectilinear \<or> circular"
    "unbounded \<longrightarrow> \<not> rectilinear"
    "unbounded \<longrightarrow> \<not> circular"
  shows "\<not> (natural \<and> unbounded)"
  using assms by auto

lemma a_sufficiently_long_finite_segment_for_each_construction_does_not_give_one_segment_for_every_construction:
  shows "(\<forall> n::nat. \<exists> length::nat. n < length) \<and> \<not> (\<exists> length::nat. \<forall> n::nat. n \<le> length)"
  by presburger

lemma universal_species_restrictions_cover_every_instance_of_a_genus:
  fixes magnitude infinite :: "'kind \<Rightarrow> bool"
    and species :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. magnitude k \<longrightarrow> (\<exists> s. species k s)"
    "\<forall> k s. species k s \<longrightarrow> \<not> infinite k"
  shows "\<not> (\<exists> k. magnitude k \<and> infinite k)"
  using assms by auto

lemma arbitrarily_many_parts_of_one_quantity_do_not_require_ever_larger_wholes:
  fixes whole :: "nat"
    and length :: "nat \<Rightarrow> nat"
  assumes "\<forall> stage. length stage = whole"
  shows "\<forall> stage. length (stage + 1) = length stage \<and> stage < stage + 1"
  using assms by auto

lemma successive_realization_of_every_phase_does_not_supply_a_time_when_all_phases_are_present:
  shows "(\<forall> n::nat. \<exists> t::nat. n = t) \<and> \<not> (\<exists> t::nat. \<forall> n::nat. n = t)"
  by presburger

lemma realizing_every_finite_stage_does_not_furnish_a_stage_beyond_all_natural_numbers:
  shows "(\<forall> n::nat. \<exists> stage::nat. n \<le> stage) \<and> \<not> (\<exists> stage::nat. \<forall> n::nat. n \<le> stage)"
  by presburger

lemma the_availability_of_each_polygon_in_a_possible_construction_differs_from_all_polygons_in_one_construction:
  shows "(\<forall> n::nat. \<exists> k::nat. n \<le> k) \<and> \<not> (\<exists> k::nat. \<forall> n::nat. n \<le> k)"
  using realizing_every_finite_stage_does_not_furnish_a_stage_beyond_all_natural_numbers .

lemma every_specific_finite_extension_may_be_compatible_although_no_finite_stage_contains_all_extensions:
  shows "\<forall> n::nat. \<exists> m::nat. n < m \<and> n \<le> m"
  by presburger

lemma the_wisdom_text_excludes_an_unnumbered_created_collection_under_the_stated_reading:
  fixes created :: "'kind \<Rightarrow> bool"
    and counts :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
    and assigned :: "'kind \<Rightarrow> nat"
  assumes "\<forall> k. created k \<longrightarrow> counts k (assigned k)"
  shows "\<forall> k. created k \<longrightarrow> (\<exists> n. counts k n)"
  using assms by auto

lemma a_smith_requires_concurrent_instruments_without_requiring_every_replacement_hammer:
  fixes first spare :: "'kind"
    and hammer available :: "'kind \<Rightarrow> bool"
  assumes "hammer first \<and> available first"
    "hammer spare \<and> \<not> available spare"
  shows "(\<exists> k. hammer k \<and> available k) \<and> \<not> (\<forall> k. hammer k \<longrightarrow> available k)"
  using assms by auto

lemma the_example_of_the_day_distinguishes_successive_existence_from_simultaneous_presence:
  shows "(\<forall> n::nat. \<exists> t::nat. n = t) \<and> \<not> (\<exists> t::nat. \<forall> n::nat. n = t)"
  using successive_realization_of_every_phase_does_not_supply_a_time_when_all_phases_are_present .

lemma the_number_of_sides_transfers_successive_growth_to_polygon_species:
  shows "\<forall> bound::nat. \<exists> index::nat. bound < index + 3"
  by presburger

lemma compatibility_of_a_successor_with_each_finite_count_does_not_remove_the_bound_of_any_one_species:
  fixes current :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
  shows "\<exists> n. count current < n"
  by presburger

end
