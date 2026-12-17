theory The_Foundation_And_The_Three_Combustible_Materials
  imports Lombard_Final_Repentance_And_Venial_Faults_Arguments Habitual_Splendor_And_The_Bridal_Image_In_Ephesians
begin

lemma if_only_structural_members_can_be_called_built_upon_the_foundation_a_defect_outside_the_structure_is_excluded:
  fixes material :: "'x"
    and structural builtUpon :: "'x \<Rightarrow> bool"
  assumes "\<not> structural material"
    "\<forall> x. builtUpon x \<longrightarrow> structural x"
  shows "\<not> builtUpon material"
  using assms by blast

lemma the_locative_reading_of_upon_allows_the_material_to_be_beside_a_building_without_being_a_structural_part:
  fixes store :: "'x"
    and beside structural removable atopInBroadSense :: "'x \<Rightarrow> bool"
  assumes "beside store"
    "\<not> structural store \<and> removable store"
    "\<forall> x. beside x \<longrightarrow> atopInBroadSense x"
  shows "(atopInBroadSense store \<and> \<not> structural store \<and> removable store) \<and> \<not> (\<forall> x. atopInBroadSense x \<longrightarrow> structural x)"
  using assms by blast

lemma lesser_faults_in_a_person_dying_with_grave_fault_challenge_an_unrestricted_promise_to_everyone_with_the_materials:
  fixes person :: "'p"
    and possesses saved :: "'p \<Rightarrow> bool"
  assumes "possesses person"
    "\<not> saved person"
  shows "\<not> (\<forall> p. possesses p \<longrightarrow> saved p)"
  using assms by blast

lemma faith_formed_by_charity_limits_the_promise_even_where_two_people_have_the_combustible_materials:
  fixes first second :: "'p"
    and material charity foundation underPromise :: "'p \<Rightarrow> bool"
  assumes "material first \<and> material second"
    "charity first \<and> \<not> charity second"
    "\<forall> p. foundation p \<longleftrightarrow> charity p"
    "\<forall> p. underPromise p \<longleftrightarrow> material p \<and> foundation p"
  shows "(underPromise first \<and> \<not> underPromise second) \<and> \<not> (\<forall> p. material p \<longrightarrow> underPromise p)"
  using assms by blast

lemma the_same_person_can_do_works_of_charity_and_need_forgiveness_therefore_the_two_dispositions_cannot_be_separated_simply_by_occurrence_of_fault:
  fixes person :: "'p"
    and loves sins :: "'p \<Rightarrow> bool"
  assumes "loves person"
    "sins person"
  shows "(loves person \<and> sins person) \<and> \<not> (\<forall> p. loves p \<longrightarrow> \<not> sins p)"
  using assms by blast

lemma an_occasional_fault_quickly_removed_by_charity_does_not_amount_to_building_with_a_lasting_attachment:
  fixes mature :: "'p"
    and sins attached builds fervent quicklyCleared :: "'p \<Rightarrow> bool"
  assumes "sins mature"
    "\<not> attached mature"
    "\<forall> p. builds p \<longrightarrow> attached p"
    "fervent mature"
    "\<forall> p. fervent p \<longrightarrow> quicklyCleared p"
  shows "quicklyCleared mature \<and> \<not> (\<forall> p. sins p \<longrightarrow> builds p)"
proof -
 note n = admitting_venial_faults_does_not_imply_building_with_combustible_materials[where mature=mature and veniallySins=sins and attached=attached and buildsWood=builds, OF assms(1-3)]
 from n assms(4,5) show ?thesis by blast
qed

lemma four_distinct_degrees_cannot_be_exhausted_by_three_materials_if_each_must_have_its_own_degree:
  fixes a b c :: "nat"
  assumes "a < b \<and> b < c"
  shows "\<exists> d. d \<noteq> a \<and> d \<noteq> b \<and> d \<noteq> c"
proof -
 show ?thesis using assms by (intro exI[of _ "Suc c"]) auto
qed

lemma the_three_materials_can_mark_an_order_of_attachment_without_exhausting_all_individual_degrees:
  fixes wood hay stubble :: "'m"
    and weight duration :: "'m \<Rightarrow> nat"
  assumes "weight stubble < weight hay"
    "weight hay < weight wood"
    "\<forall> a b. weight a < weight b \<longrightarrow> duration a < duration b"
  shows "(duration stubble < duration hay \<and> duration hay < duration wood \<and> duration stubble < duration wood) \<and> duration stubble \<noteq> duration wood"
proof -
 note h = the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation[where wood=wood and hay=hay and stubble=stubble and attachment=weight and duration=duration, OF assms]
 from h show ?thesis by auto
qed

lemma pauls_builder_who_endures_loss_and_is_saved_gives_a_case_of_loss_without_final_exclusion:
  fixes builder :: "'p"
    and suffers saved excluded :: "'p \<Rightarrow> bool"
  assumes "suffers builder"
    "saved builder"
    "\<forall> p. excluded p \<longrightarrow> \<not> saved p"
  shows "(suffers builder \<and> \<not> excluded builder) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> excluded p)"
  using assms by blast

lemma the_preserved_foundation_and_the_warning_in_galatians_exclude_unremitted_works_of_the_flesh_as_the_figure_of_the_saved_builder:
  fixes builder :: "'p"
    and attached removed stands saved persistsInGrave goodCare :: "'p \<Rightarrow> bool"
  assumes "attached builder \<and> removed builder"
    "stands builder"
    "\<forall> p. removed p \<longrightarrow> stands p \<longrightarrow> saved p"
    "\<forall> p. persistsInGrave p \<longrightarrow> \<not> saved p"
    "goodCare builder"
  shows "(attached builder \<and> goodCare builder \<and> saved builder) \<and> \<not> persistsInGrave builder"
proof -
 note h = removable_material_can_leave_the_foundation_intact[where attachment=attached and removed=removed and foundationRemains=stands and saved=saved and a=builder, OF assms(1-3)]
 from h assms(4,5) show ?thesis by blast
qed

end
