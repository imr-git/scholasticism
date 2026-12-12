theory Genus_And_Accident
  imports Matter_And_Subsistence
begin

lemma priority_in_understanding_excludes_a_genus_for_the_absolute_first:
  assumes "\<And>a x. genus_of a x \<Longrightarrow> conceptually_prior a x" "\<not> (\<exists>a. conceptually_prior a g)"
  shows "\<not> (\<exists>a. genus_of a g)" using assms by blast

lemma being_as_such_cannot_supply_a_genus_with_an_external_difference:
  assumes "being_is_genus \<Longrightarrow> \<exists>d. is_difference d \<and> \<not> is_being d" "\<And>d. is_difference d \<Longrightarrow> is_being d"
  shows "\<not> being_is_genus" using assms by blast

lemma subsistence_alone_does_not_put_god_in_the_category_of_substance:
  assumes act: "essence \<noteq> being \<Longrightarrow> receptive essence" and reception: "\<And>e. receptive e \<Longrightarrow> potential e"
    and pure: "\<not> potential essence" and generic: "genus_member \<Longrightarrow> essence \<noteq> being" and sub: subsists
  shows "subsists \<and> \<not> genus_member"
proof -
  have identity: "essence = being"
    by (rule pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being[where receptive=receptive and potential=potential])
       (use act reception pure in auto)
  from identity generic sub show ?thesis by blast
qed

lemma the_absence_of_a_generic_definition_leaves_the_route_from_effects_open:
  assumes "\<not> generic" "definition_available \<Longrightarrow> generic" "essential_proof \<Longrightarrow> definition_available" effect_proof
  shows "\<not> definition_available \<and> \<not> essential_proof \<and> effect_proof" using assms by blast

lemma exemplary_measure_does_not_imply_a_common_genus:
  assumes "exemplar g creature" "\<And>a b. exemplar a b \<Longrightarrow> measure_of a b"
    "\<And>a b. proportionate a b \<Longrightarrow> same_genus a b" "\<not> same_genus g creature"
  shows "measure_of g creature \<and> \<not> proportionate g creature \<and> \<not> (\<forall>a b. measure_of a b \<longrightarrow> same_genus a b)"
  using assms by blast

lemma shared_predication_of_wisdom_leaves_its_mode_of_being_open:
  "\<exists>(wise :: bool \<Rightarrow> bool) (receives_as_accident :: bool \<Rightarrow> bool). wise True \<and> wise False \<and>
    receives_as_accident False \<and> \<not> receives_as_accident True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>x. \<not> x"]) simp

lemma an_inhering_accident_requires_a_subject_capable_of_receiving_it:
  assumes "simple_form g" "\<And>x. simple_form x \<Longrightarrow> \<not> subject x" "\<And>a x. inheres a x \<Longrightarrow> subject x"
  shows "\<not> (\<exists>a. inheres a g)" using assms by blast

lemma what_is_its_act_of_being_excludes_an_extraneous_addition:
  assumes "g = being" "\<And>a. \<not> added a being"
  shows "\<not> (\<exists>a. added a g)" using assms by auto

lemma proper_accidents_also_require_an_explanatory_source:
  assumes "\<And>a. accident a \<Longrightarrow> \<not> proper a \<Longrightarrow> \<exists>x. prior x g"
    "\<And>a. accident a \<Longrightarrow> proper a \<Longrightarrow> \<exists>x. causes_in x g" "\<not> (\<exists>x. prior x g)" "\<not> (\<exists>x. causes_in x g)"
  shows "\<not> (\<exists>a. accident a)" using assms by blast

lemma distinct_categorial_principles_can_depend_on_one_extracategorial_source:
  assumes "\<And>x. category_first x \<Longrightarrow> depends x substance" "depends substance g"
    "\<And>x y z. depends x y \<Longrightarrow> depends y z \<Longrightarrow> depends x z" "\<not> category_first g"
  shows "(\<forall>x. category_first x \<longrightarrow> depends x g) \<and> \<not> category_first g" using assms by blast

end
