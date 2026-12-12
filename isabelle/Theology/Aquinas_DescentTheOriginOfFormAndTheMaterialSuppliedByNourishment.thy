theory Aquinas_DescentTheOriginOfFormAndTheMaterialSuppliedByNourishment
  imports Aquinas_ThePortionsOfAMealAndTheContinuityOfTheLivingBody Lombard_Sanctification_And_Divine_Agency_Arguments
begin

lemma being_from_the_substance_of_a_parent_does_not_require_that_the_material_was_once_an_actual_part_of_a_completed_organ:
  fixes portion :: "'material"
    and fromParent potentialForParent actualMember :: "'material \<Rightarrow> bool"
  assumes "fromParent portion \<and> potentialForParent portion"
    "\<not> actualMember portion"
  shows "(fromParent portion \<and> potentialForParent portion \<and> \<not> actualMember portion) \<and> \<not> (\<forall> x. fromParent x \<longrightarrow> actualMember x)"
  using assms by blast

lemma resemblance_to_a_grandparent_does_not_require_that_this_food_was_previously_in_the_grandparent:
  fixes grandparent :: "'ancestor"
    and meal :: "'material"
    and formativeSource :: "'ancestor \<Rightarrow> bool"
    and previouslyIn :: "'material \<Rightarrow> 'ancestor \<Rightarrow> bool"
  assumes "formativeSource grandparent"
    "\<not> previouslyIn meal grandparent"
  shows "(formativeSource grandparent \<and> \<not> previouslyIn meal grandparent) \<and> \<not> (\<forall> a. formativeSource a \<longrightarrow> previouslyIn meal a)"
  using assms by blast

lemma an_animal_that_supplies_food_need_not_belong_to_the_familial_chain_of_the_person_nourished:
  fixes ancestor foodAnimal :: "'source"
    and contributes belongsToLineage :: "'source \<Rightarrow> bool"
  assumes "contributes foodAnimal \<and> \<not> belongsToLineage foodAnimal"
    "belongsToLineage ancestor"
  shows "(contributes foodAnimal \<and> belongsToLineage ancestor \<and> ancestor \<noteq> foodAnimal) \<and> \<not> (\<forall> x. contributes x \<longrightarrow> belongsToLineage x)"
  using assms by metis

lemma being_in_an_ancestor_by_origin_must_be_distinguished_from_the_actual_presence_of_this_individuals_material_and_proximate_formative_power:
  fixes remote :: "'human"
    and originalSource containsStrictMatter containsProximate :: "'human \<Rightarrow> bool"
  assumes "originalSource remote"
    "\<not> containsStrictMatter remote \<and> \<not> containsProximate remote"
  shows "(originalSource remote \<and> \<not> containsStrictMatter remote \<and> \<not> containsProximate remote) \<and> \<not> (\<forall> x. originalSource x \<longrightarrow> containsStrictMatter x \<and> containsProximate x)"
  using assms by blast

lemma aristotles_residue_of_useful_nourishment_is_distinguished_from_both_waste_and_a_dissolved_member:
  fixes sample :: "'portion"
    and useful waste dissolved :: "'portion \<Rightarrow> bool"
  assumes "useful sample \<or> waste sample \<or> dissolved sample"
    "\<not> waste sample"
    "\<not> dissolved sample"
  shows "useful sample \<and> \<not> (waste sample \<or> dissolved sample)"
  using assms by blast

lemma the_capacity_to_generate_the_whole_precedes_determination_to_one_member_in_the_proposed_account:
  fixes portion :: "'material"
    and fromFood specific whole suitable :: "'material \<Rightarrow> bool"
  assumes "fromFood portion"
    "whole portion"
    "\<forall> x. whole x \<longrightarrow> \<not> specific x"
    "\<forall> x. fromFood x \<longrightarrow> whole x \<longrightarrow> suitable x"
  shows "(suitable portion \<and> \<not> specific portion \<and> fromFood portion) \<and> \<not> (\<forall> x. suitable x \<longrightarrow> specific x)"
  using the_generative_material_is_potential_to_the_whole_in_aquinas_account[where material=portion and fromNutrition=fromFood and determinateMember=specific and potentialToWhole=whole and suitableAsSeed=suitable, OF assms] assms(1) by blast

lemma each_horn_of_the_dissolved_member_proposal_fails_to_explain_the_power_to_generate_an_entire_animal:
  fixes proposed :: "'fragment"
    and loses retained allParts generatesWhole division :: "'fragment \<Rightarrow> bool"
  assumes "loses proposed \<or> retained proposed \<or> allParts proposed"
    "\<forall> x. loses x \<longrightarrow> \<not> generatesWhole x"
    "\<forall> x. retained x \<longrightarrow> \<not> generatesWhole x"
    "\<forall> x. allParts x \<longrightarrow> division x"
    "\<not> division proposed"
  shows "\<not> generatesWhole proposed \<and> \<not> allParts proposed"
  using assms by blast

lemma the_capacities_of_a_material_instrument_and_of_the_living_principal_have_distinct_sources_in_the_printed_sentence:
  fixes parent instrument :: "'agent"
    and child :: "'effect"
    and communicates :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and produces principally :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "communicates parent instrument"
    "produces instrument child"
    "\<forall> x y e. communicates x y \<longrightarrow> produces y e \<longrightarrow> principally x e"
    "\<not> principally instrument child"
  shows "(produces instrument child \<and> principally parent child \<and> parent \<noteq> instrument) \<and> \<not> (\<forall> x e. produces x e \<longrightarrow> principally x e)"
  using the_effect_of_a_generated_animal_can_be_attributed_to_its_parents_living_power_and_to_the_instrument_that_receives_it[where parent=parent and seed=instrument and offspring=child and imparts=communicates and produces=produces and principally=principally, OF assms] .

lemma greater_expenditure_on_bodily_maintenance_leaves_less_nutritive_surplus_given_an_equal_total_supply:
  fixes maintenanceA maintenanceB residualA residualB :: "nat"
  assumes "maintenanceA + residualA = maintenanceB + residualB"
    "maintenanceA < maintenanceB"
  shows "residualB < residualA \<and> residualA \<noteq> residualB"
  using assms by arith

lemma two_distinct_relations_to_the_parent_can_explain_damascenes_expression_without_the_prior_removal_of_a_part:
  fixes m :: "'material"
    and powerFrom couldNourish actuallyMember naturalGeneration :: "'material \<Rightarrow> bool"
  assumes "powerFrom m \<and> couldNourish m"
    "\<forall> x. powerFrom x \<longrightarrow> couldNourish x \<longrightarrow> naturalGeneration x"
    "\<not> actuallyMember m"
  shows "(naturalGeneration m \<and> \<not> actuallyMember m) \<and> \<not> (\<forall> x. naturalGeneration x \<longrightarrow> actuallyMember x)"
  using assms by blast

lemma a_formative_influence_can_reach_a_descendant_through_an_intervening_parent_while_the_same_material_was_absent_from_the_grandparent:
  fixes grandparent parent child :: "'human"
    and derives :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
    and earlierMaterial :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
  assumes "derives grandparent parent"
    "derives parent child"
    "\<forall> x y z. derives x y \<longrightarrow> derives y z \<longrightarrow> derives x z"
    "\<not> earlierMaterial child grandparent"
  shows "(derives grandparent child \<and> \<not> earlierMaterial child grandparent) \<and> \<not> (\<forall> x y. derives x y \<longrightarrow> earlierMaterial y x)"
  using assms by blast

lemma the_food_animals_material_contribution_preserves_the_distinction_between_a_dietary_source_and_a_relative:
  fixes animal parent :: "'being"
    and feeds descent relative :: "'being \<Rightarrow> bool"
  assumes "feeds animal \<and> \<not> descent animal"
    "relative parent"
    "\<forall> x. relative x \<longrightarrow> descent x"
  shows "(feeds animal \<and> \<not> relative animal \<and> descent parent) \<and> \<not> (\<forall> x. feeds x \<longrightarrow> relative x)"
  using assms by blast

lemma common_bodily_descent_does_not_transfer_the_mode_of_ordinary_generation_to_christ:
  fixes levi christ :: "'human"
    and lineage seminal tithed :: "'human \<Rightarrow> bool"
  assumes "lineage levi \<and> lineage christ"
    "seminal levi"
    "\<not> seminal christ"
    "\<forall> p. tithed p \<longrightarrow> seminal p"
    "\<forall> p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
  shows "(lineage christ \<and> \<not> seminal christ \<and> \<not> tithed christ) \<and> tithed levi \<and> \<not> (\<forall> x. lineage x \<longrightarrow> seminal x)"
  using levi_and_christ_share_lineage_without_sharing_the_levitical_tithe[where levi=levi and christ=christ and lineage=lineage and seminal=seminal and tithed=tithed, OF assms] assms by blast

end
