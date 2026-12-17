theory Aquinas_TheModelInTheMindAndTheMaterialInstance
  imports Aquinas_TheSubjectOfAChangeAndTheCauseOfMatter
begin

lemma remoteness_from_the_divine_species_excludes_exemplarity_only_if_every_copy_shares_its_exemplars_species:
  fixes god creature :: "'kind"
    and sameSpecies madeAfter :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> sameSpecies creature god"
    "\<forall> x y. madeAfter x y \<longrightarrow> sameSpecies x y"
  shows "\<not> madeAfter creature god \<and> \<not> (\<forall> x. madeAfter x god)"
  using assms by blast

lemma the_inference_from_a_material_individual_to_a_separate_human_exemplar_requires_an_intraspecific_source:
  fixes individual :: "'kind"
    and participant human separate :: "'kind \<Rightarrow> bool"
    and sameSpecies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "participant individual \<and> human individual"
    "\<forall> x. participant x \<longrightarrow> (\<exists> y. separate y \<and> sameSpecies x y)"
    "\<forall> x y. human x \<longrightarrow> sameSpecies x y \<longrightarrow> human y"
  shows "\<exists> y. separate y \<and> human y"
  using assms by blast

lemma the_universal_scope_of_a_definition_does_not_alone_supply_its_object_with_separate_subsistence:
  fixes humanity :: "'kind"
    and definedUniversally abstractInThought subsistsApart :: "'kind \<Rightarrow> bool"
  assumes "definedUniversally humanity"
    "\<forall> x. definedUniversally x \<longrightarrow> abstractInThought x"
    "\<forall> x. abstractInThought x \<longrightarrow> subsistsApart x"
  shows "abstractInThought humanity \<and> subsistsApart humanity"
  using assms by blast

lemma the_priority_of_being_to_life_does_not_identify_three_separate_subsisting_causes:
  fixes stone plant mind :: "'person"
    and being life wisdom :: "'person \<Rightarrow> bool"
    and giverOfBeing giverOfLife giverOfWisdom :: "'kind"
  assumes "(\<forall> p. wisdom p \<longrightarrow> life p) \<and> (\<forall> p. life p \<longrightarrow> being p)"
    "(being stone \<and> \<not> life stone) \<and> (life plant \<and> \<not> wisdom plant) \<and> wisdom mind"
    "giverOfBeing = giverOfLife \<and> giverOfLife = giverOfWisdom"
  shows "(being mind \<and> life mind \<and> wisdom mind) \<and> (\<not> (\<forall> p. being p \<longrightarrow> life p) \<and> \<not> (\<forall> p. life p \<longrightarrow> wisdom p)) \<and> giverOfBeing = giverOfWisdom"
  using assms by metis

lemma augustines_principal_reasons_in_divine_intelligence_do_not_require_an_external_pattern_for_creation:
  fixes reason :: "'kind"
    and firstExemplar divineIdea withinMind outsideStandard :: "'kind \<Rightarrow> bool"
  assumes "firstExemplar reason"
    "\<forall> f. firstExemplar f \<longrightarrow> divineIdea f"
    "\<forall> f. divineIdea f \<longrightarrow> withinMind f"
    "\<forall> f. withinMind f \<longrightarrow> \<not> outsideStandard f"
  shows "(withinMind reason \<and> \<not> outsideStandard reason) \<and> (\<forall> f. firstExemplar f \<longrightarrow> \<not> outsideStandard f)"
  using assms by blast

lemma the_artisans_external_pattern_and_internal_design_can_each_determine_the_form_produced:
  fixes sketch internalDesign :: "'kind"
    and consulted conceived determinesForm externalPattern :: "'kind \<Rightarrow> bool"
  assumes "consulted sketch \<and> conceived internalDesign"
    "externalPattern sketch \<and> \<not> externalPattern internalDesign"
    "\<forall> x. consulted x \<or> conceived x \<longrightarrow> determinesForm x"
  shows "(determinesForm sketch \<and> determinesForm internalDesign) \<and> \<not> (\<forall> f. determinesForm f \<longrightarrow> externalPattern f)"
  using assms by blast

lemma the_intended_distinction_of_natural_things_requires_distinct_accounts_under_one_divine_essence:
  fixes first second whole :: "'person"
    and plan means :: "'person \<Rightarrow> 'kind"
    and partOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and known :: "'kind \<Rightarrow> bool"
    and ideaOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "partOf first whole \<and> partOf second whole"
    "plan first \<noteq> plan second"
    "known (plan whole)"
    "\<forall> x w. partOf x w \<longrightarrow> known (plan w) \<longrightarrow> known (plan x)"
    "\<forall> x. ideaOf (plan x) x"
    "means first = means second"
  shows "(known (plan first) \<and> known (plan second)) \<and> (means first = means second \<and> (\<exists> f g. f \<noteq> g \<and> ideaOf f first \<and> ideaOf g second))"
  proof -
  have accounts: "known (plan first) \<and> known (plan second) \<and> plan first \<noteq> plan second" using an_intended_order_of_a_whole_requires_accounts_of_its_different_parts[where first=first and second=second and whole=whole and plan=plan and partOf=partOf and knowsPlan=known, OF assms(1,2,3,4)] .
  have difference: "plan first \<noteq> plan second" using accounts by blast
  have models: "means first = means second \<and> (\<exists> f g. f \<noteq> g \<and> ideaOf f first \<and> ideaOf g second)" using one_essence_can_be_considered_under_several_creaturely_modes_of_imitation[where first=first and second=second and mode=plan and ideaOf=ideaOf and means=means, OF difference assms(5,6)] .
  show ?thesis using accounts models by blast
qed

lemma a_created_prototype_need_not_be_the_first_exemplar_of_what_imitates_it:
  fixes work prototype god :: "'kind"
    and modeledOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and firstSource :: "'kind \<Rightarrow> bool"
  assumes "modeledOn work prototype"
    "modeledOn prototype god"
    "\<forall> a b c. modeledOn a b \<longrightarrow> modeledOn b c \<longrightarrow> modeledOn a c"
    "\<forall> x. modeledOn x god \<longrightarrow> \<not> firstSource x"
  shows "(modeledOn work prototype \<and> modeledOn work god) \<and> \<not> firstSource prototype"
  using assms by blast

lemma a_house_can_represent_its_mental_plan_without_sharing_the_designers_species:
  fixes work creator :: "'kind"
    and representsPlan sameSpecies modeledOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "representsPlan work creator"
    "\<not> sameSpecies work creator"
    "\<forall> w a. representsPlan w a \<longrightarrow> modeledOn w a"
  shows "(modeledOn work creator \<and> \<not> sameSpecies work creator) \<and> \<not> (\<forall> x y. modeledOn x y \<longrightarrow> sameSpecies x y)"
  using assms by blast

lemma the_materiality_of_the_human_species_excludes_a_separate_immaterial_human_of_that_species:
  fixes individual higher :: "'kind"
    and human inMatter separate sourceForIndividual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> inMatter x"
    "\<forall> x. separate x \<longrightarrow> \<not> inMatter x"
    "human individual"
    "separate higher \<and> sourceForIndividual higher"
  shows "(\<not> (\<exists> x. human x \<and> separate x) \<and> \<not> human higher) \<and> (sourceForIndividual higher \<and> higher \<noteq> individual)"
  using assms by metis

lemma abstracting_one_species_from_two_material_individuals_does_not_require_a_third_separate_individual:
  fixes first second :: "'person"
    and account :: "'person \<Rightarrow> 'kind"
    and human material :: "'person \<Rightarrow> bool"
  assumes "human first \<and> human second"
    "first \<noteq> second"
    "account first = account second"
    "\<forall> p. human p \<longrightarrow> material p"
  shows "(\<exists> p q. p \<noteq> q \<and> human p \<and> human q \<and> account p = account q) \<and> \<not> (\<exists> p. human p \<and> \<not> material p)"
  using assms by blast

lemma life_itself_can_name_the_transcendent_source_or_a_communicated_power_without_positing_an_intermediate_god:
  fixes god gift :: "'kind"
    and calledLife isUltimate isCommunicated isOtherGod :: "'kind \<Rightarrow> bool"
  assumes "calledLife god \<and> calledLife gift"
    "isUltimate god \<and> \<not> isCommunicated god"
    "isCommunicated gift \<and> \<not> isUltimate gift"
    "\<forall> x. isOtherGod x \<longrightarrow> isUltimate x"
  shows "(calledLife god \<and> calledLife gift \<and> god \<noteq> gift) \<and> (\<not> isOtherGod gift \<and> \<not> (\<forall> x. calledLife x \<longrightarrow> isUltimate x))"
  using assms by metis

end
