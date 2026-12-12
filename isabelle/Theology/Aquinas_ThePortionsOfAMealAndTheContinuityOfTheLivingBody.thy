theory Aquinas_ThePortionsOfAMealAndTheContinuityOfTheLivingBody
  imports Aquinas_TheFirstCompletionOfKindsAndTheCreationOfIndividualSouls Lombard_Ancestral_Disorder_Arguments
begin

lemma excluding_all_nutritional_incorporation_by_matthew_requires_discharge_of_every_portion_of_every_swallowed_food:
  fixes partOf :: "'portion \<Rightarrow> 'food \<Rightarrow> bool"
    and swallowed :: "'food \<Rightarrow> bool"
    and discharged incorporated :: "'portion \<Rightarrow> bool"
  assumes "\<forall> f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> discharged p"
    "\<forall> p. discharged p \<longrightarrow> \<not> incorporated p"
  shows "(\<forall> f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> \<not> incorporated p) \<and> \<not> (\<exists> f p. swallowed f \<and> partOf p f \<and> incorporated p)"
  using excluding_food_from_the_transmitted_substance_by_matthew_requires_the_exclusion_to_reach_each_part[where partOf=partOf and swallowed=swallowed and discharged=discharged and incorporated=incorporated, OF assms] .

lemma changing_material_constituents_would_exclude_real_flesh_only_if_membership_required_the_constituents_permanent_presence:
  fixes p :: "'portion"
    and wasFlesh remains :: "'portion \<Rightarrow> bool"
  assumes "wasFlesh p"
    "\<not> remains p"
  shows "(wasFlesh p \<and> \<not> remains p) \<and> \<not> (\<forall> x. wasFlesh x \<longrightarrow> remains x)"
  using assms by blast

lemma failure_to_restore_the_organ_does_not_imply_that_nutrition_cannot_replace_any_of_its_material:
  fixes portion root :: "'loss"
    and replaced :: "'loss \<Rightarrow> bool"
  assumes "replaced portion"
    "\<not> replaced root"
  shows "(replaced portion \<and> \<not> replaced root \<and> portion \<noteq> root) \<and> \<not> (\<forall> x. \<not> replaced x)"
  using assms by metis

lemma the_replacement_of_some_losses_and_the_eventual_loss_of_capacity_do_not_make_death_impossible:
  fixes early late :: "'stage"
    and canReplace restored :: "'stage \<Rightarrow> bool"
  assumes "canReplace early"
    "\<forall> t. canReplace t \<longrightarrow> restored t"
    "\<not> canReplace late"
  shows "(restored early \<and> early \<noteq> late) \<and> \<not> (\<forall> t. canReplace t)"
  using assms by metis

lemma a_requirement_of_permanent_original_material_would_preclude_persistence_across_complete_gradual_replacement:
  fixes original retained :: "'portion \<Rightarrow> bool"
    and sameIndividual :: "bool"
  assumes "sameIndividual"
    "\<forall> p. original p \<longrightarrow> \<not> retained p"
  shows "sameIndividual \<and> \<not> (sameIndividual \<longrightarrow> (\<exists> p. original p \<and> retained p))"
  using assms by blast

lemma the_loss_of_the_foods_previous_form_can_be_its_acquisition_as_material_of_the_living_members:
  fixes suitable waste :: "'portion"
    and onceFood entersBody sentOut :: "'portion \<Rightarrow> bool"
  assumes "onceFood suitable \<and> entersBody suitable"
    "onceFood waste \<and> sentOut waste"
    "\<forall> p. sentOut p \<longrightarrow> \<not> entersBody p"
  shows "(onceFood suitable \<and> entersBody suitable \<and> suitable \<noteq> waste) \<and> \<not> (\<forall> p. onceFood p \<longrightarrow> sentOut p)"
  using assms by metis

lemma peter_and_martin_can_exemplify_one_nature_with_different_designated_bodies:
  fixes peter martin :: "'human"
    and body :: "'human \<Rightarrow> 'body"
    and kind :: "'human \<Rightarrow> 'species"
  assumes "kind peter = kind martin"
    "body peter \<noteq> body martin"
  shows "(kind peter = kind martin \<and> peter \<noteq> martin) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> body x = body y)"
  using assms by metis

lemma restricting_resurrection_to_matter_transmitted_from_adam_differs_from_denying_that_food_can_at_any_time_become_flesh:
  fixes ancestral dietary :: "'matter"
    and flesh descended rises :: "'matter \<Rightarrow> bool"
  assumes "descended ancestral"
    "flesh dietary"
    "\<not> descended dietary"
    "\<forall> p. rises p \<longleftrightarrow> descended p"
  shows "(flesh dietary \<and> \<not> rises dietary \<and> rises ancestral) \<and> \<not> (\<forall> p. flesh p \<longrightarrow> rises p)"
  using lombards_resurrection_criterion_distinguishes_flesh_formed_from_food_from_the_substance_transmitted_by_descent[where ancestral=ancestral and dietary=dietary and flesh=flesh and throughDescent=descended and rises=rises, OF assms] assms(2) by blast

lemma the_corruptibility_of_a_living_body_and_the_plurality_of_its_species_exclude_two_restrictions_to_original_matter:
  fixes peter martin :: "'human"
    and human :: "'human \<Rightarrow> bool"
    and canLeave canEnter confined :: "bool"
  assumes "canLeave"
    "canLeave \<longrightarrow> canEnter"
    "human peter \<and> human martin"
    "peter \<noteq> martin"
    "confined \<longrightarrow> (\<forall> x y. human x \<longrightarrow> human y \<longrightarrow> x = y)"
  shows "canEnter \<and> \<not> confined"
  using assms by blast

lemma the_first_theory_of_ancestral_matter_requires_more_than_rarefaction_to_explain_a_real_increase_of_substance:
  fixes growth :: "'event"
    and rarefies converts newlyCreated :: "'event \<Rightarrow> bool"
  assumes "rarefies growth \<or> converts growth \<or> newlyCreated growth"
    "\<not> rarefies growth"
    "\<not> newlyCreated growth"
  shows "converts growth \<and> \<not> (rarefies growth \<or> newlyCreated growth)"
  using assms by blast

lemma the_natural_growth_of_a_plant_tests_the_universal_extension_of_the_no_conversion_theory:
  fixes plantGrowth :: "'event"
    and vegetative natural rarefies converts :: "'event \<Rightarrow> bool"
  assumes "vegetative plantGrowth \<and> natural plantGrowth"
    "\<forall> e. natural e \<longrightarrow> rarefies e \<or> converts e"
    "\<not> rarefies plantGrowth"
  shows "(vegetative plantGrowth \<and> converts plantGrowth) \<and> \<not> (\<forall> e. vegetative e \<longrightarrow> \<not> converts e)"
  using assms by blast

lemma the_power_communicated_to_a_generative_instrument_supplies_an_argument_for_at_least_that_power_in_the_principal:
  fixes principal instrument :: "'agent"
    and acts :: "'agent \<Rightarrow> bool"
    and derives :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "derives instrument principal"
    "acts instrument"
    "\<forall> x y. derives x y \<longrightarrow> acts x \<longrightarrow> acts y"
  shows "(acts instrument \<and> acts principal) \<and> \<not> (\<forall> x. derives x principal \<longrightarrow> acts x \<longrightarrow> \<not> acts principal)"
  using assms by blast

lemma the_need_to_restore_an_adults_lost_tissue_refutes_limiting_foods_incorporation_to_increase_in_size:
  fixes replacement :: "'portion"
    and restores flesh belongs enlarges :: "'portion \<Rightarrow> bool"
  assumes "restores replacement"
    "\<forall> p. restores p \<longrightarrow> flesh p"
    "\<forall> p. flesh p \<longrightarrow> belongs p"
    "\<not> enlarges replacement"
  shows "(belongs replacement \<and> \<not> enlarges replacement) \<and> \<not> (\<forall> p. belongs p \<longrightarrow> enlarges p)"
  using nutritive_replacement_is_genuine_bodily_assimilation[where nourishment=replacement and replacesLostTissue=restores and receivesFleshForm=flesh and belongsToLivingBody=belongs, OF assms(1-3)] assms(4) by blast

lemma each_meal_having_a_discharged_part_is_consistent_with_another_part_becoming_flesh:
  fixes meal :: "'food"
    and retained :: "'portion"
    and partOf :: "'portion \<Rightarrow> 'food \<Rightarrow> bool"
    and swallowed :: "'food \<Rightarrow> bool"
    and discharged incorporated :: "'portion \<Rightarrow> bool"
  assumes "\<forall> f. swallowed f \<longrightarrow> (\<exists> p. partOf p f \<and> discharged p)"
    "swallowed meal"
    "partOf retained meal"
    "incorporated retained"
    "\<forall> p. discharged p \<longrightarrow> \<not> incorporated p"
  shows "(\<exists> p. partOf p meal \<and> discharged p \<and> p \<noteq> retained) \<and> \<not> (\<forall> f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> discharged p)"
  using a_discharged_part_of_each_food_can_coexist_with_the_incorporation_of_another_part[where meal=meal and retained=retained and partOf=partOf and swallowed=swallowed and discharged=discharged and incorporated=incorporated, OF assms] by blast

lemma a_portion_which_leaves_later_can_have_been_assimilated_in_the_intervening_time:
  fixes now later :: "'time"
    and p :: "'portion"
    and belongs :: "'portion \<Rightarrow> 'time \<Rightarrow> bool"
  assumes "belongs p now"
    "\<not> belongs p later"
  shows "(now \<noteq> later \<and> belongs p now \<and> \<not> belongs p later) \<and> \<not> (\<forall> x. \<not> belongs x later \<longrightarrow> \<not> belongs x now)"
  using assms by metis

lemma the_formal_and_material_descriptions_of_the_same_fire_can_persist_and_change_over_the_same_interval:
  fixes first second :: "'stage"
    and form :: "'stage \<Rightarrow> 'form"
    and material :: "'stage \<Rightarrow> 'matter"
  assumes "form first = form second"
    "material first \<noteq> material second"
  shows "(form first = form second \<and> material first \<noteq> material second) \<and> \<not> (\<forall> x y. form x = form y \<longrightarrow> material x = material y)"
  using assms by blast

lemma replacement_of_an_incomplete_nutritional_material_does_not_require_restoration_of_a_lost_root_of_the_species_power:
  fixes resource lostMember :: "'loss"
    and restored rootRemains :: "'loss \<Rightarrow> bool"
  assumes "restored resource \<and> rootRemains resource"
    "\<not> restored lostMember"
  shows "(resource \<noteq> lostMember \<and> restored resource \<and> rootRemains resource) \<and> \<not> (\<forall> x. restored x)"
  using assms by metis

lemma conversion_exceeding_matching_or_falling_short_of_loss_yields_three_distinct_phases:
  fixes young mature old :: "'stage"
    and adds loses :: "'stage \<Rightarrow> nat"
  assumes "loses young < adds young"
    "adds mature = loses mature"
    "adds old < loses old"
  shows "young \<noteq> mature \<and> mature \<noteq> old \<and> young \<noteq> old"
  using assms by (metis less_irrefl less_asym)

lemma a_chain_of_successive_replacements_can_preserve_one_living_individual_even_with_different_material_at_its_endpoints:
  fixes early middle late :: "'stage"
    and living :: "'stage \<Rightarrow> 'being"
    and material :: "'stage \<Rightarrow> 'matter"
  assumes "living early = living middle"
    "living middle = living late"
    "material early \<noteq> material late"
  shows "(living early = living late \<and> material early \<noteq> material late) \<and> \<not> (\<forall> x y. living x = living y \<longrightarrow> material x = material y)"
  using assms by metis

end
