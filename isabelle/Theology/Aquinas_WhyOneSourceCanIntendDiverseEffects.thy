theory Aquinas_WhyOneSourceCanIntendDiverseEffects
  imports Aquinas_ThreeReadingsOfTheBeginningOfCreation
begin

lemma a_natural_rule_assigning_only_one_effect_to_one_agent_excludes_any_second_effect_of_that_agent:
  fixes god :: "'person"
    and first second :: "'kind"
    and singleAgent :: "'person \<Rightarrow> bool"
    and made :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "singleAgent god"
    "\<forall> g x y. singleAgent g \<longrightarrow> made g x \<longrightarrow> made g y \<longrightarrow> x = y"
    "first \<noteq> second"
  shows "\<not> (made god first \<and> made god second)"
  using assms by blast

lemma likeness_to_one_exemplar_yields_one_effect_only_if_the_model_individuates_its_copies:
  fixes first second :: "'kind"
    and model :: "'person"
    and exemplarOf :: "'kind \<Rightarrow> 'person"
  assumes "exemplarOf first = model \<and> exemplarOf second = model"
    "first \<noteq> second"
  shows "exemplarOf first = exemplarOf second \<and> \<not> (\<forall> x y. exemplarOf x = exemplarOf y \<longrightarrow> x = y)"
  using assms by metis

lemma being_directed_to_the_same_end_excludes_diverse_means_only_where_that_end_uniquely_fixes_its_means:
  fixes first second goodness :: "'kind"
    and toward :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "toward first goodness \<and> toward second goodness"
    "\<forall> x y e. toward x e \<longrightarrow> toward y e \<longrightarrow> x = y"
  shows "first = second \<and> \<not> (first \<noteq> second)"
  using assms by blast

lemma the_separations_of_light_and_waters_in_genesis_give_two_witnesses_to_divine_distinction:
  fixes light dark upper lower :: "'kind"
    and separates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "separates light dark \<and> separates upper lower"
    "\<forall> x. \<not> separates x x"
  shows "(light \<noteq> dark \<and> upper \<noteq> lower) \<and> (\<exists> x y. separates x y \<and> x \<noteq> y)"
  using assms by metis

lemma an_explanation_of_order_by_separation_can_presuppose_the_same_material_that_universal_creation_explains:
  fixes work :: "'person"
    and mixture :: "'kind"
    and constitutes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and contributes fromFirst isUsedInSeparation :: "'kind \<Rightarrow> bool"
  assumes "constitutes mixture work"
    "\<forall> f x. constitutes f x \<longrightarrow> contributes f"
    "\<forall> f. contributes f \<longrightarrow> fromFirst f"
    "isUsedInSeparation mixture"
  shows "(isUsedInSeparation mixture \<and> fromFirst mixture) \<and> \<not> (\<forall> f. isUsedInSeparation f \<longrightarrow> \<not> fromFirst f)"
  using prime_matter_depends_on_the_cause_of_being[where thing=work and primeMatter=mixture and constitutes=constitutes and contributesToBeing=contributes and fromFirstCause=fromFirst] assms by blast

lemma the_forms_the_materials_must_receive_can_require_different_material_dispositions:
  fixes first second :: "'person"
    and material :: "'person \<Rightarrow> 'kind"
    and suitable :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "suitable first (material first) \<and> suitable second (material second)"
    "\<forall> m. suitable first m \<longrightarrow> \<not> suitable second m"
  shows "material first \<noteq> material second \<and> \<not> (\<exists> m. suitable first m \<and> suitable second m)"
  using assms by metis

lemma avicennas_three_respects_specify_a_secondary_distribution_which_the_creation_premise_excludes_for_incorruptible_effects:
  fixes towardFirst towardSelf asPossible :: "'kind"
    and lowerMind celestialSoul celestialBody secondary god :: "'person"
    and issuesIn :: "'kind \<Rightarrow> 'person"
    and incorruptible :: "'person \<Rightarrow> bool"
    and produces creates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "(issuesIn towardFirst = lowerMind \<and> issuesIn towardSelf = celestialSoul) \<and> issuesIn asPossible = celestialBody"
    "(lowerMind \<noteq> celestialSoul \<and> lowerMind \<noteq> celestialBody) \<and> celestialSoul \<noteq> celestialBody"
    "incorruptible lowerMind"
    "\<forall> a x. produces a x \<longrightarrow> incorruptible x \<longrightarrow> creates a x"
    "\<forall> a x. creates a x \<longrightarrow> a = god"
    "secondary \<noteq> god"
  shows "((towardFirst \<noteq> towardSelf \<and> towardFirst \<noteq> asPossible) \<and> towardSelf \<noteq> asPossible) \<and> \<not> produces secondary lowerMind"
  using avicennas_distinct_respects_of_intellection_explain_how_one_first_intelligence_can_be_assigned_three_effects[where towardFirst=towardFirst and towardSelf=towardSelf and asPossible=asPossible and lowerMind=lowerMind and celestialSoul=celestialSoul and celestialBody=celestialBody and issuesIn=issuesIn] assms by blast

lemma concurrence_without_an_intention_for_the_complete_order_would_make_that_order_incidental:
  fixes god :: "'person"
    and whole :: "'kind"
    and concurs incidental :: "'kind \<Rightarrow> bool"
    and intends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "concurs whole"
    "\<forall> w. concurs w \<longrightarrow> (\<not> (\<exists> a. intends a w)) \<longrightarrow> incidental w"
    "\<not> incidental whole"
    "\<forall> a. intends a whole \<longrightarrow> a = god"
  shows "intends god whole \<and> \<not> (\<forall> a. \<not> intends a whole)"
  using assms by metis

lemma each_created_representative_can_receive_a_complement_within_the_communicated_good_of_the_whole:
  fixes chosen :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and manifests :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and due :: "'kind \<Rightarrow> bool"
  assumes "creature chosen"
    "\<forall> x. creature x \<longrightarrow> (\<exists> f. due f \<and> \<not> manifests x f)"
    "\<forall> f. due f \<longrightarrow> (\<exists> y. creature y \<and> manifests y f)"
  shows "(\<exists> y f. creature y \<and> y \<noteq> chosen \<and> manifests y f \<and> \<not> manifests chosen f) \<and> \<not> (\<forall> z. creature z \<longrightarrow> z = chosen)"
  using complementary_creatures_and_diverse_perfections[where creature=creature and manifest=manifests and dueInWhole=due] assms by blast

lemma one_voluntary_agent_can_actualize_more_than_one_form_conceived_by_that_agent:
  fixes agent :: "'person"
    and one two :: "'kind"
    and understands chooses makes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "understands agent one \<and> understands agent two"
    "chooses agent one \<and> chooses agent two"
    "\<forall> a x. understands a x \<longrightarrow> chooses a x \<longrightarrow> makes a x"
    "one \<noteq> two"
  shows "(makes agent one \<and> makes agent two) \<and> \<not> (\<forall> x y. makes agent x \<longrightarrow> makes agent y \<longrightarrow> x = y)"
  using assms by blast

lemma diverse_intelligible_exemplars_are_compatible_with_the_one_divine_essence_as_their_common_principle:
  fixes first second :: "'person"
    and mode means :: "'person \<Rightarrow> 'kind"
    and ideaOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "mode first \<noteq> mode second"
    "\<forall> x. ideaOf (mode x) x"
    "means first = means second"
  shows "(means first = means second \<and> (\<exists> f g. f \<noteq> g \<and> ideaOf f first \<and> ideaOf g second)) \<and> first \<noteq> second"
  using one_essence_can_be_considered_under_several_creaturely_modes_of_imitation[where first=first and second=second and mode=mode and ideaOf=ideaOf and means=means] assms by metis

lemma a_single_inadequate_means_cannot_supply_every_perfection_required_of_the_created_order:
  fixes sole :: "'person"
    and available :: "'person \<Rightarrow> bool"
    and gives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and due :: "'kind \<Rightarrow> bool"
  assumes "\<exists> f. due f \<and> \<not> gives sole f"
    "\<forall> f. due f \<longrightarrow> (\<exists> m. available m \<and> gives m f)"
  shows "\<exists> m f. available m \<and> m \<noteq> sole \<and> gives m f \<and> \<not> gives sole f"
  using assms by metis

end
