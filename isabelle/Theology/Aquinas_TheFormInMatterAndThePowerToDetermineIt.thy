theory Aquinas_TheFormInMatterAndThePowerToDetermineIt
  imports Aquinas_CorruptionPersistenceAndWhatGodActuallyConserves
begin

lemma the_inference_from_like_generation_to_an_embodied_generator_requires_the_material_mode_of_likeness_to_cover_all_causes:
  fixes god parent :: "'agent"
    and produces materialForm :: "'agent \<Rightarrow> bool"
  assumes "\<not> materialForm god"
    "produces parent"
    "\<forall> a. produces a \<longrightarrow> materialForm a"
  shows "\<not> produces god \<and> materialForm parent"
  using assms by blast

lemma a_general_practical_rule_requires_an_identification_of_this_case_before_it_determines_which_material_effect_to_produce:
  fixes thinker :: "'agent"
    and item :: "'object"
    and generalJudgment :: "'agent \<Rightarrow> bool"
    and knowsCase determines :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "generalJudgment thinker"
    "knowsCase thinker item"
    "\<forall> a x. generalJudgment a \<longrightarrow> knowsCase a x \<longrightarrow> determines a x"
  shows "(generalJudgment thinker \<and> knowsCase thinker item) \<and> determines thinker item"
  using assms by blast

lemma assigning_a_particular_form_to_a_secondary_cause_excludes_a_first_cause_only_if_both_cannot_cause_under_different_descriptions:
  fixes first secondary :: "'source"
    and thisForm :: "'form"
    and assignedBy :: "'source \<Rightarrow> 'source \<Rightarrow> 'form \<Rightarrow> bool"
    and makes able :: "'source \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "assignedBy first secondary thisForm"
    "makes secondary thisForm"
    "\<forall> a b f. assignedBy a b f \<longrightarrow> able a f"
  shows "(makes secondary thisForm \<and> able first thisForm) \<and> \<not> (\<forall> a b f. assignedBy a b f \<longrightarrow> \<not> able a f)"
  using assms by blast

lemma the_formation_of_the_first_human_from_earth_gives_a_case_without_a_preceding_human_generator:
  fixes adam earth :: "'thing"
    and formedFrom priorOfKind :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and generated directlyFormed :: "'thing \<Rightarrow> bool"
  assumes "formedFrom adam earth"
    "generated adam \<or> directlyFormed adam"
    "\<forall> b. generated b \<longrightarrow> (\<exists> p. priorOfKind p b)"
    "\<forall> p. \<not> priorOfKind p adam"
  shows "formedFrom adam earth \<and> directlyFormed adam \<and> \<not> generated adam"
  using the_first_human_body_lacks_a_prior_human_generator[where firstBody=adam and ordinaryGeneration=generated and directlyFormed=directlyFormed and priorOfKind=priorOfKind, OF assms(2,3,4)] assms by blast

lemma the_producer_of_the_material_principle_can_actualize_a_passive_potency_within_the_scope_of_its_power:
  fixes god :: "'agent"
    and material :: "'matter"
    and produces governs able :: "'agent \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes "produces god material"
    "\<forall> a m. produces a m \<longrightarrow> governs a m"
    "\<forall> a m. governs a m \<longrightarrow> able a m"
  shows "governs god material \<and> able god material"
  using the_creator_can_actualize_the_passive_potency_of_matter[where god=god and matter=material and produces=produces and holdsPowerOver=governs and canActualize=able, OF assms] assms by blast

lemma power_over_a_form_and_matter_and_likeness_in_species_supply_distinct_grounds_for_a_cause_to_produce_a_composite:
  fixes parent god :: "'agent"
    and sameSpecies containsPower canGiveForm :: "'agent \<Rightarrow> bool"
  assumes "sameSpecies parent"
    "\<not> sameSpecies god"
    "containsPower god"
    "\<forall> a. sameSpecies a \<longrightarrow> canGiveForm a"
    "\<forall> a. containsPower a \<longrightarrow> canGiveForm a"
  shows "(canGiveForm parent \<and> canGiveForm god) \<and> \<not> (\<forall> a. canGiveForm a \<longrightarrow> sameSpecies a)"
  using assms by blast

lemma an_angel_can_apply_bodily_seeds_without_having_power_over_the_origin_of_the_material_principles_employed:
  fixes parent farming angel :: "'act"
    and uses :: "'act \<Rightarrow> 'seed \<Rightarrow> bool"
    and helps creates :: "'act \<Rightarrow> bool"
  assumes "\<exists> s. uses parent s"
    "\<exists> s. uses farming s"
    "\<exists> s. uses angel s"
    "\<forall> x s. uses x s \<longrightarrow> helps x"
    "\<forall> x. creates x \<longrightarrow> (\<forall> s. \<not> uses x s)"
  shows "(helps angel \<and> \<not> creates angel) \<and> \<not> (\<forall> x. helps x \<longrightarrow> creates x)"
  using the_parent_the_farmer_and_the_angel_can_supply_conditions_for_growth_without_creating_the_principles_they_use[where parenting=parent and cultivation=farming and angelicWork=angel and uses=uses and helpsGeneration=helps and createsFromNothing=creates, OF assms] by blast

lemma knowledge_of_the_two_proper_formal_ratios_allows_the_universal_intellect_to_choose_between_determinate_effects:
  fixes first other :: "'form"
    and understood chosen impressed :: "'form \<Rightarrow> bool"
  assumes "understood first \<and> understood other"
    "chosen first \<and> \<not> chosen other"
    "\<forall> f. understood f \<longrightarrow> chosen f \<longrightarrow> impressed f"
  shows "(understood other \<and> \<not> chosen other) \<and> impressed first \<and> first \<noteq> other"
  using assms by metis

lemma giving_a_secondary_agent_its_determinate_power_and_possessing_adequate_power_over_the_same_effect_leave_no_exclusive_secondary_domain:
  fixes maker minister :: "'agent"
    and shape :: "'form"
    and appoints :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'form \<Rightarrow> bool"
    and able :: "'agent \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "appoints maker minister shape"
    "\<forall> x y f. appoints x y f \<longrightarrow> able y f"
    "\<forall> x y f. appoints x y f \<longrightarrow> able x f"
  shows "(able maker shape \<and> able minister shape) \<and> \<not> (\<forall> x y f. appoints x y f \<longrightarrow> \<not> able x f)"
  using assms by blast

end
