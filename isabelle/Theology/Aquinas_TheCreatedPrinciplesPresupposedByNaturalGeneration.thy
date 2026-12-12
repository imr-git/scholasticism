theory Aquinas_TheCreatedPrinciplesPresupposedByNaturalGeneration
  imports Aquinas_SignsOfAnOriginAndTheLimitsOfATrace
begin

lemma having_no_matter_as_a_part_is_consistent_with_inhering_in_existing_matter:
  fixes form :: "'kind"
    and body :: "'person"
    and materialPart subjectFor :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. \<not> materialPart p form"
    "subjectFor body form"
  shows "((\<forall> p. \<not> materialPart p form) \<and> (\<exists> p. subjectFor p form)) \<and> \<not> (\<forall> f. (\<forall> p. \<not> materialPart p f) \<longrightarrow> (\<forall> p. \<not> subjectFor p f))"
  using assms by blast

lemma excluding_a_substantial_effect_from_accidental_agency_requires_the_assumption_that_the_quality_acts_by_itself:
  fixes generation :: "'kind"
    and natural byQualityAlone substantial separateCreation :: "'kind \<Rightarrow> bool"
  assumes "substantial generation"
    "\<forall> x. natural x \<longrightarrow> byQualityAlone x"
    "\<forall> x. byQualityAlone x \<longrightarrow> \<not> substantial x"
    "natural generation \<or> separateCreation generation"
  shows "\<not> natural generation \<and> separateCreation generation"
  using assms by blast

lemma the_absence_of_a_same_kind_parent_would_force_separate_creation_only_if_all_natural_generation_were_univocal:
  fixes caseOfDecay :: "'kind"
    and natural univocal createdSeparately :: "'kind \<Rightarrow> bool"
  assumes "\<not> univocal caseOfDecay"
    "\<forall> e. natural e \<longrightarrow> univocal e"
    "natural caseOfDecay \<or> createdSeparately caseOfDecay"
  shows "\<not> natural caseOfDecay \<and> createdSeparately caseOfDecay"
  using assms by blast

lemma making_a_natural_product_uncreated_requires_that_creation_be_a_fresh_operation_in_every_natural_generation:
  fixes product :: "'kind"
    and creature newCreation :: "'kind \<Rightarrow> bool"
  assumes "creature product"
    "\<not> newCreation product"
  shows "(creature product \<and> \<not> newCreation product) \<and> \<not> (\<forall> x. creature x \<longrightarrow> newCreation x)"
  using assms by blast

lemma the_trees_visible_growth_can_follow_from_a_seed_without_the_tree_having_been_present_in_its_full_size:
  fixes seed matureTree :: "'kind"
    and hasTreeCapacity hasMatureForm :: "'kind \<Rightarrow> bool"
  assumes "hasTreeCapacity seed \<and> \<not> hasMatureForm seed"
    "hasMatureForm matureTree"
  shows "(hasTreeCapacity seed \<and> seed \<noteq> matureTree) \<and> \<not> (\<forall> x. hasTreeCapacity x \<longrightarrow> hasMatureForm x)"
  using assms by metis

lemma the_prior_potentiality_of_a_form_is_compatible_with_its_first_actuality_at_generation:
  fixes previous subsequent :: "'kind"
    and material :: "'kind \<Rightarrow> 'person"
    and canTakeForm actualForm :: "'kind \<Rightarrow> bool"
  assumes "material previous = material subsequent"
    "canTakeForm previous \<and> \<not> actualForm previous"
    "actualForm subsequent"
  shows "(material previous = material subsequent \<and> previous \<noteq> subsequent) \<and> \<not> (\<forall> s. canTakeForm s \<longrightarrow> actualForm s)"
  using assms by metis

lemma a_generated_composite_can_be_naturally_produced_without_an_independent_creation_of_its_inherent_form:
  fixes whole form :: "'kind"
    and subsists independentlyCreated inherent producedByNature becomesActual :: "'kind \<Rightarrow> bool"
  assumes "producedByNature whole \<and> becomesActual form"
    "inherent form"
    "\<forall> x. independentlyCreated x \<longrightarrow> subsists x"
    "\<forall> x. inherent x \<longrightarrow> \<not> subsists x"
  shows "(producedByNature whole \<and> becomesActual form \<and> \<not> independentlyCreated form) \<and> \<not> (\<forall> x. becomesActual x \<longrightarrow> independentlyCreated x)"
  using what_is_created_properly_and_what_is_concreated[where subsists=subsists and createdProperly=independentlyCreated and accessory=inherent, OF assms(3,4)] assms(1,2) by blast

lemma a_forms_actual_beginning_can_coincide_with_a_composites_production_without_an_independent_production_of_the_form:
  fixes composite form :: "'kind"
    and beginning :: "'kind \<Rightarrow> nat"
    and madeInOwnRight :: "'kind \<Rightarrow> bool"
  assumes "beginning form = beginning composite"
    "madeInOwnRight composite \<and> \<not> madeInOwnRight form"
  shows "(beginning form = beginning composite \<and> madeInOwnRight composite) \<and> \<not> (\<forall> x y. beginning x = beginning y \<longrightarrow> madeInOwnRight y \<longrightarrow> madeInOwnRight x)"
  using assms by blast

lemma the_active_quality_can_be_a_means_by_which_a_substance_produces_a_like_substance:
  fixes generator offspring :: "'person"
    and quality :: "'kind"
    and usesQuality :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sameKind :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and sufficientByItself :: "'kind \<Rightarrow> bool"
  assumes "usesQuality generator quality"
    "sameKind generator offspring"
    "\<not> sufficientByItself quality"
  shows "(usesQuality generator quality \<and> sameKind generator offspring) \<and> \<not> (\<forall> a q. usesQuality a q \<longrightarrow> sufficientByItself q)"
  using assms by blast

lemma allowing_an_analogous_agent_for_one_class_does_not_remove_the_same_kind_generator_required_in_the_other:
  fixes lower higher :: "'kind"
    and natural universalSuffices requiresSameKind separatelyCreated :: "'kind \<Rightarrow> bool"
  assumes "natural lower \<and> universalSuffices lower"
    "natural higher \<and> requiresSameKind higher"
    "\<forall> x. requiresSameKind x \<longrightarrow> \<not> universalSuffices x"
    "\<forall> x. natural x \<longrightarrow> \<not> separatelyCreated x"
  shows "(universalSuffices lower \<and> \<not> universalSuffices higher) \<and> (\<not> separatelyCreated lower \<and> \<not> separatelyCreated higher)"
  using assms by blast

lemma decay_in_a_closed_vessel_without_larvae_refutes_the_sufficiency_of_decay_alone_in_redis_comparison:
  fixes accessible closedVessel :: "'kind"
    and decays admitsFlies hasLarvae :: "'kind \<Rightarrow> bool"
  assumes "decays accessible \<and> admitsFlies accessible \<and> hasLarvae accessible"
    "decays closedVessel \<and> \<not> admitsFlies closedVessel \<and> \<not> hasLarvae closedVessel"
  shows "(\<exists> x. decays x \<and> admitsFlies x \<and> hasLarvae x) \<and> \<not> (\<forall> x. decays x \<longrightarrow> hasLarvae x)"
  using assms by blast

lemma a_naturally_generated_product_can_be_a_creature_by_dependence_on_a_created_material_principle:
  fixes generation :: "'kind"
    and natural creation productIsCreature :: "'kind \<Rightarrow> bool"
    and changes uses :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and originallyCreated :: "'person \<Rightarrow> bool"
  assumes "natural generation"
    "\<forall> x. natural x \<longrightarrow> (\<exists> m. changes x m)"
    "\<forall> x m. changes x m \<longrightarrow> uses x m"
    "\<forall> x m. creation x \<longrightarrow> \<not> uses x m"
    "\<forall> x m. natural x \<longrightarrow> uses x m \<longrightarrow> originallyCreated m"
    "\<forall> x m. uses x m \<longrightarrow> originallyCreated m \<longrightarrow> productIsCreature x"
  shows "(productIsCreature generation \<and> \<not> creation generation) \<and> (\<exists> m. uses generation m \<and> originallyCreated m)"
  using natural_generation_presupposes_created_material[where generation=natural and creation=creation and changesMaterial=changes and uses=uses, OF assms(2,3,4)] assms by blast

end
