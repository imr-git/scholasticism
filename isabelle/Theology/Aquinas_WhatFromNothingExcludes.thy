theory Aquinas_WhatFromNothingExcludes
  imports Aquinas_TheEndCommunicatedByTheFirstAgent
begin

lemma the_reported_distinction_excludes_creation_from_nothing_only_when_a_proposed_usage_is_made_universal:
  fixes reordered absoluteCreation :: "'kind"
    and calledCreation priorMaterial :: "'kind \<Rightarrow> bool"
  assumes "calledCreation reordered \<and> priorMaterial reordered"
    "\<not> priorMaterial absoluteCreation"
  shows "((\<forall> x. calledCreation x \<longrightarrow> priorMaterial x) \<longrightarrow> \<not> calledCreation absoluteCreation) \<and> (calledCreation absoluteCreation \<longrightarrow> \<not> (\<forall> x. calledCreation x \<longrightarrow> priorMaterial x)) \<and> calledCreation reordered"
  using assms by blast

lemma augustines_interpretation_of_the_evils_of_isaiah_does_not_make_moral_evil_a_product_of_the_divine_nature:
  fixes sinner :: "'person"
    and penalty :: "'kind"
    and adverseTo :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and just morallyEvil :: "'kind \<Rightarrow> bool"
  assumes "adverseTo penalty sinner"
    "just penalty"
    "\<forall> p. just p \<longrightarrow> \<not> morallyEvil p"
  shows "(adverseTo penalty sinner \<and> \<not> morallyEvil penalty) \<and> \<not> (\<forall> x p. adverseTo x p \<longrightarrow> morallyEvil x)"
  using assms by blast

lemma placing_a_good_starting_point_above_no_starting_material_is_not_yet_a_ranking_of_the_two_acts:
  fixes creation improvement fromNothing :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "rank fromNothing < rank improvement"
    "\<forall> op. rank op \<le> rank creation"
  shows "creation \<noteq> fromNothing \<and> \<not> (\<forall> op. rank op \<le> rank fromNothing)"
  using assms by (metis not_less)

lemma parsing_nothing_as_the_material_of_a_statue_would_require_something_to_supply_the_bronze_role:
  fixes statue work :: "'kind"
    and bronze :: "'person"
    and supplies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and materialProduction :: "'kind \<Rightarrow> bool"
  assumes "supplies bronze statue"
    "\<forall> k. materialProduction k \<longrightarrow> (\<exists> m. supplies m k)"
    "\<forall> m. \<not> supplies m work"
  shows "(\<not> materialProduction work \<and> (\<exists> m. supplies m statue)) \<and> work \<noteq> statue"
  using assms by metis

lemma a_world_formed_from_matter_is_compatible_with_the_matter_itself_being_made_without_an_earlier_material:
  fixes matter world :: "'kind"
    and hasMaterial :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and made :: "'kind \<Rightarrow> bool"
  assumes "made matter \<and> made world"
    "\<forall> m. \<not> hasMaterial matter m"
    "hasMaterial world matter"
  shows "(made matter \<and> \<not> (\<exists> m. hasMaterial matter m)) \<and> (made world \<and> (\<exists> m. hasMaterial world m)) \<and> matter \<noteq> world"
  using assms by metis

lemma the_broader_scriptural_use_of_creating_can_include_a_work_excluded_by_the_proper_definition_in_the_gloss:
  fixes work :: "'person"
    and proper broad :: "'kind"
    and fromNothing fromMatter :: "'person \<Rightarrow> bool"
    and calledCreation :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromMatter work"
    "\<not> fromNothing work"
    "\<forall> x. calledCreation proper x \<longleftrightarrow> fromNothing x"
    "\<forall> x. calledCreation broad x \<longleftrightarrow> (fromNothing x \<or> fromMatter x)"
  shows "(calledCreation broad work \<and> \<not> calledCreation proper work) \<and> ((\<forall> x. calledCreation proper x \<longrightarrow> calledCreation broad x) \<and> proper \<noteq> broad)"
  using the_scriptural_synonymy_of_creating_and_making_preserves_the_narrower_proper_sense_of_creation[where work=work and proper=proper and broad=broad and fromNothing=fromNothing and fromMatter=fromMatter and calledCreation=calledCreation, OF assms] assms by blast

lemma what_is_presupposed_by_particular_generation_cannot_be_independent_of_the_universal_production_of_being:
  fixes material :: "'kind"
    and particularSubject belongsToBeing produced independentlyPrior :: "'kind \<Rightarrow> bool"
  assumes "particularSubject material \<and> belongsToBeing material"
    "\<forall> x. belongsToBeing x \<longrightarrow> produced x"
    "\<forall> x. independentlyPrior x \<longrightarrow> belongsToBeing x \<and> \<not> produced x"
  shows "(particularSubject material \<and> produced material) \<and> \<not> (\<exists> x. independentlyPrior x)"
  using creation_presupposes_no_independent_subject[where belongsToBeing=belongsToBeing and produced=produced and presupposed=independentlyPrior, OF assms(2,3)] assms by blast

lemma creating_a_bishop_can_presuppose_the_person_whose_office_is_new:
  fixes appointee :: "'person"
    and before after :: "'kind"
    and existsAt holdsOffice :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "existsAt appointee before \<and> existsAt appointee after"
    "\<not> holdsOffice appointee before \<and> holdsOffice appointee after"
  shows "(existsAt appointee before \<and> \<not> holdsOffice appointee before \<and> holdsOffice appointee after) \<and> \<not> (\<forall> p. holdsOffice p after \<longrightarrow> \<not> existsAt p before)"
  using assms by blast

lemma ranking_by_the_result_places_creation_over_generation_and_generation_over_alteration_despite_their_poorer_starting_terms:
  fixes alteration generation creation :: "'kind"
    and startRank endRank actRank :: "'kind \<Rightarrow> nat"
  assumes "endRank alteration < endRank generation \<and> endRank generation < endRank creation"
    "startRank generation < startRank alteration"
    "\<forall> x y. endRank x < endRank y \<longrightarrow> actRank x < actRank y"
  shows "(actRank alteration < actRank generation \<and> actRank generation < actRank creation) \<and> \<not> (\<forall> x y. startRank x < startRank y \<longrightarrow> actRank x < actRank y)"
  using assms by (metis less_asym)

lemma noon_follows_morning_without_being_made_of_morning:
  fixes morning noon :: "'kind"
    and laterThan fromMaterial :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "laterThan noon morning"
    "\<not> fromMaterial noon morning"
  shows "(laterThan noon morning \<and> \<not> fromMaterial noon morning) \<and> \<not> (\<forall> x y. laterThan x y \<longrightarrow> fromMaterial x y)"
  using assms by blast

lemma denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent:
  fixes effect :: "'person"
    and fromMaterial :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> m. \<not> fromMaterial effect m"
    "\<forall> t. present effect t"
  shows "(\<not> (\<exists> m. fromMaterial effect m) \<and> \<not> (\<exists> t. \<not> present effect t)) \<and> \<not> ((\<not> (\<exists> m. fromMaterial effect m)) \<longrightarrow> (\<exists> t. \<not> present effect t))"
  using assms by blast

end
