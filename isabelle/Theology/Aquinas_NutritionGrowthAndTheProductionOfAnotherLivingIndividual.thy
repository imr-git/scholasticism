theory Aquinas_NutritionGrowthAndTheProductionOfAnotherLivingIndividual
  imports Aquinas_ThreeKindsOfSoulFourGradesOfLifeAndFiveFamiliesOfPower
begin

lemma calling_a_capacity_natural_would_exclude_it_from_life_only_if_the_two_classes_were_disjoint:
  fixes feeding growth generation :: "'kind"
    and natural vital :: "'kind \<Rightarrow> bool"
  assumes "natural feeding \<and> natural growth \<and> natural generation"
    "\<forall> x. natural x \<longrightarrow> \<not> vital x"
  shows "\<not> vital feeding \<and> \<not> vital growth \<and> \<not> vital generation"
  using assms by blast

lemma the_generation_of_lifeless_things_blocks_an_inference_from_generation_alone_to_a_vital_power:
  fixes animal inanimate :: "'kind"
    and generated vital :: "'kind \<Rightarrow> bool"
  assumes "generated animal \<and> vital animal"
    "generated inanimate \<and> \<not> vital inanimate"
  shows "(generated inanimate \<and> \<not> vital inanimate) \<and> animal \<noteq> inanimate \<and> \<not> (\<forall> x. generated x \<longrightarrow> vital x)"
  using assms by metis

lemma one_cause_for_kind_and_size_in_an_inanimate_case_would_collapse_growth_into_generation_only_under_a_transfer_rule:
  fixes lifeless living :: "'person"
    and givesKind givesSize :: "'person \<Rightarrow> 'kind"
    and higher :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "givesKind lifeless = givesSize lifeless"
    "higher living lifeless"
    "\<forall> x y. higher y x \<longrightarrow> givesKind x = givesSize x \<longrightarrow> givesKind y = givesSize y"
  shows "givesKind living = givesSize living \<and> givesKind lifeless = givesSize lifeless"
  using assms by blast

lemma identifying_the_source_of_existence_and_its_preservation_would_identify_generation_and_nutrition_if_both_concerned_the_same_subject_in_the_same_way:
  fixes individual :: "'person"
    and origin keeper :: "'person \<Rightarrow> 'kind"
    and generation nutrition :: "'kind"
  assumes "origin individual = generation"
    "keeper individual = nutrition"
    "\<forall> x. origin x = keeper x"
  shows "generation = nutrition \<and> origin individual = nutrition"
  using assms by metis

lemma the_effects_of_feeding_can_preserve_a_mature_individual_without_entailing_growth_or_reproduction_on_each_occasion:
  fixes maintenance :: "'kind"
    and fed grows reproduces :: "'kind \<Rightarrow> bool"
  assumes "fed maintenance"
    "\<not> grows maintenance"
    "\<not> reproduces maintenance"
  shows "(fed maintenance \<and> \<not> grows maintenance \<and> \<not> reproduces maintenance) \<and> \<not> (\<forall> e. fed e \<longrightarrow> grows e \<or> reproduces e)"
  using assms by blast

lemma acquiring_existence_reaching_due_size_and_maintaining_size_can_be_differentiated_by_three_stages_of_one_life:
  fixes birth maturity maintenance :: "'kind"
    and alive fullSize :: "'kind \<Rightarrow> bool"
    and age :: "'kind \<Rightarrow> nat"
  assumes "alive birth \<and> \<not> fullSize birth"
    "alive maturity \<and> fullSize maturity"
    "alive maintenance \<and> fullSize maintenance"
    "age maturity < age maintenance"
  shows "(birth \<noteq> maturity \<and> maturity \<noteq> maintenance \<and> birth \<noteq> maintenance) \<and> \<not> (\<forall> t. alive t \<longrightarrow> fullSize t)"
  using assms by (metis less_irrefl)

lemma generation_can_preserve_the_kind_in_another_individual_while_nutrition_preserves_its_own_subject:
  fixes parent offspring :: "'person"
    and generatedBy nourishedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and kind :: "'person \<Rightarrow> 'kind"
  assumes "generatedBy offspring parent"
    "\<forall> x. \<not> generatedBy x x"
    "nourishedBy parent parent"
    "kind offspring = kind parent"
  shows "(offspring \<noteq> parent \<and> kind offspring = kind parent \<and> nourishedBy parent parent) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> x = y)"
  proof -
  note h = generation_reaches_another_individual[where parent=parent and offspring=offspring and generatedBy=generatedBy and nourishedBy=nourishedBy, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma nutrition_can_serve_reproduction_both_directly_and_by_supporting_the_growth_required_for_maturity:
  fixes adult :: "'kind"
    and mature nourished grown canGenerate :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. canGenerate x \<longrightarrow> mature x"
    "\<forall> x. mature x \<longrightarrow> grown x"
    "\<forall> x. grown x \<longrightarrow> nourished x"
    "canGenerate adult"
  shows "(mature adult \<and> grown adult \<and> nourished adult) \<and> (\<forall> x. canGenerate x \<longrightarrow> nourished x)"
  using assms by blast

lemma using_a_natural_quality_as_an_instrument_is_compatible_with_an_intrinsic_living_principle:
  fixes digestion :: "'kind"
    and usesQuality fromLife natural vital :: "'kind \<Rightarrow> bool"
  assumes "usesQuality digestion \<and> fromLife digestion"
    "\<forall> x. usesQuality x \<longrightarrow> natural x"
    "\<forall> x. fromLife x \<longrightarrow> vital x"
  shows "(natural digestion \<and> vital digestion) \<and> \<not> (\<forall> x. natural x \<longrightarrow> \<not> vital x)"
  using assms by blast

lemma an_intrinsic_contribution_from_the_parent_distinguishes_living_generation_from_the_externally_explained_case:
  fixes reproduction inanimate :: "'kind"
    and generated contributed :: "'kind \<Rightarrow> bool"
  assumes "generated reproduction \<and> contributed reproduction"
    "generated inanimate \<and> \<not> contributed inanimate"
  shows "(generated reproduction \<and> generated inanimate \<and> reproduction \<noteq> inanimate) \<and> \<not> (\<forall> e. generated e \<longrightarrow> contributed e)"
  using assms by metis

lemma the_same_living_kind_at_birth_and_maturity_leaves_room_for_growth_under_a_different_description:
  fixes newborn adult :: "'person"
    and kind :: "'person \<Rightarrow> 'kind"
    and size :: "'person \<Rightarrow> nat"
  assumes "kind newborn = kind adult"
    "size newborn < size adult"
  shows "(kind newborn = kind adult \<and> size newborn \<noteq> size adult) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> size x = size y)"
  using assms by (metis less_irrefl)

lemma replacing_a_loss_in_the_same_individual_requires_nourishment_even_when_no_growth_in_size_occurs:
  fixes before loss after replacement :: "nat"
  assumes "after + loss = before + replacement"
    "replacement = loss"
    "0 < loss"
  shows "after = before \<and> 0 < replacement \<and> \<not> before < after"
  using assms by arith

end
