theory Aquinas_EndsInstrumentsAndLivingExemplars
  imports Aquinas_NaturalMotionAndTheMeaningOfLife
begin

lemma the_unmoved_first_principle_would_not_live_if_life_required_change_from_potency:
  fixes god :: "'kind"
    and lives changesFromPotential :: "'kind \<Rightarrow> bool"
  assumes "\<not> changesFromPotential god"
    "\<forall> x. lives x \<longrightarrow> changesFromPotential x"
  shows "\<not> lives god"
  using assms by auto

lemma the_argument_from_a_principle_of_life_presupposes_a_distinct_source_in_every_living_being:
  fixes god :: "'kind"
    and receivesLifeFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and living :: "'kind \<Rightarrow> bool"
  assumes "\<forall> y. \<not> receivesLifeFrom god y"
    "\<forall> x. living x \<longrightarrow> (\<exists> y. receivesLifeFrom x y)"
  shows "\<not> living god"
  using assms by auto

lemma the_vegetative_requirement_excludes_incorporeal_life_only_when_generalized_beyond_corruptible_organisms:
  fixes spirit :: "'kind"
    and living vegetative embodied :: "'kind \<Rightarrow> bool"
  assumes "\<not> embodied spirit"
    "\<forall> x. living x \<longrightarrow> vegetative x"
    "\<forall> x. vegetative x \<longrightarrow> embodied x"
  shows "\<not> living spirit"
  using assms by auto

lemma the_psalmists_heart_and_flesh_are_directed_to_one_called_the_living_god:
  fixes worshiper god :: "'kind"
    and hasHeartAndFlesh living :: "'kind \<Rightarrow> bool"
    and rejoicesToward :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasHeartAndFlesh worshiper \<and> rejoicesToward worshiper god \<and> living god"
  shows "living god \<and> (\<exists> w. hasHeartAndFlesh w \<and> rejoicesToward w god)"
  using assms by auto

lemma the_grade_of_self_direction_depends_on_who_executes_receives_the_form_and_sets_the_end:
  fixes plant animal reasoner :: "'kind"
    and executes acquiresForm setsEnd :: "'kind \<Rightarrow> bool"
  assumes "executes plant \<and> \<not> acquiresForm plant"
    "executes animal \<and> acquiresForm animal \<and> \<not> setsEnd animal"
    "acquiresForm reasoner \<and> setsEnd reasoner"
  shows "\<not> (\<forall> x. executes x \<longrightarrow> acquiresForm x) \<and> \<not> (\<forall> x. acquiresForm x \<longrightarrow> setsEnd x) \<and> (\<exists> x. acquiresForm x \<and> setsEnd x)"
  using assms by auto

lemma the_art_of_navigation_orders_construction_and_construction_orders_the_work_on_the_material:
  fixes pilot builder workman :: "'kind"
    and directs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and shapesTimber :: "'kind \<Rightarrow> bool"
  assumes "directs pilot builder \<and> directs builder workman"
    "\<forall> x y z. directs x y \<longrightarrow> directs y z \<longrightarrow> directs x z"
    "shapesTimber workman \<and> \<not> shapesTimber pilot"
  shows "directs pilot workman \<and> shapesTimber workman \<and> \<not> shapesTimber pilot"
  using assms(2)[rule_format,of pilot builder workman] assms(1,3) by blast

lemma a_rational_creature_can_choose_ends_without_achieving_the_complete_independence_of_divine_life:
  fixes god human :: "'kind"
    and acts receivesForm receivesEnd independent :: "'kind \<Rightarrow> bool"
  assumes "acts god"
    "\<not> receivesForm god"
    "\<not> receivesEnd god"
    "\<forall> x. acts x \<longrightarrow> \<not> receivesForm x \<longrightarrow> \<not> receivesEnd x \<longrightarrow> independent x"
    "receivesEnd human"
  shows "independent god \<and> \<not> receivesEnd god \<and> human \<noteq> god"
  using highest_life_through_independent_operation[where god=god and operative=acts and receivesForm=receivesForm and receivesEnd=receivesEnd and independent=independent, OF assms(1-4)] assms(5) by auto

lemma an_immanent_act_can_perfect_its_agent_without_a_transition_from_incomplete_to_complete:
  fixes cutting understanding :: "'kind"
    and terminatesInPatient perfectsAgent transitionFromPotency :: "'kind \<Rightarrow> bool"
  assumes "terminatesInPatient cutting \<and> \<not> perfectsAgent cutting"
    "perfectsAgent understanding \<and> \<not> transitionFromPotency understanding"
  shows "(\<exists> x. terminatesInPatient x \<and> \<not> perfectsAgent x) \<and> \<not> (\<forall> x. perfectsAgent x \<longrightarrow> transitionFromPotency x)"
  using assms by auto

lemma identity_of_divine_life_with_divine_being_obviates_a_distinct_received_principle_of_life:
  fixes god being understanding life :: "'kind"
    and derivesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "god = being \<and> being = understanding \<and> understanding = life"
    "\<forall> x. \<not> derivesFrom god x"
  shows "god = life \<and> (\<forall> x. \<not> derivesFrom life x)"
  using assms by auto

lemma nutrition_and_generation_follow_from_the_two_needs_of_corruptible_life:
  fixes organism spirit :: "'kind"
    and corruptible needsNutrition needsGeneration :: "'kind \<Rightarrow> bool"
  assumes "corruptible organism"
    "\<forall> x. corruptible x \<longrightarrow> needsNutrition x \<and> needsGeneration x"
    "\<not> corruptible spirit"
  shows "needsNutrition organism \<and> needsGeneration organism \<and> \<not> corruptible spirit"
  using assms by auto

lemma the_parallel_terms_in_acts_would_have_identical_scope_only_on_a_uniform_reading_of_in_god:
  fixes item :: "'kind"
    and lifeInGod motionInGod :: "'kind \<Rightarrow> bool"
  assumes "\<not> motionInGod item"
    "\<forall> x. lifeInGod x \<longrightarrow> motionInGod x"
  shows "\<not> lifeInGod item"
  using assms by auto

lemma requiring_an_exemplars_mode_of_being_in_its_product_would_make_a_nonliving_product_a_counterexample:
  fixes stone :: "'kind"
    and livingInItself lifeInExemplar :: "'kind \<Rightarrow> bool"
  assumes "\<not> livingInItself stone"
    "\<forall> x. lifeInExemplar x \<longrightarrow> livingInItself x"
  shows "\<not> lifeInExemplar stone"
  using assms by auto

lemma the_objection_compares_the_ontological_rank_of_a_design_with_the_actuality_of_a_finished_thing:
  fixes design finishedHouse :: "'kind"
    and higherInLife moreActualAsHouse :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "higherInLife design finishedHouse"
    "\<not> moreActualAsHouse design finishedHouse"
  shows "\<not> (\<forall> x y. higherInLife x y \<longrightarrow> moreActualAsHouse x y)"
  using assms by auto

lemma knowledge_of_a_fault_or_an_unmade_possibility_tests_an_unrestricted_appeal_to_being_known:
  fixes fault possibleWork :: "'kind"
    and known productiveLife :: "'kind \<Rightarrow> bool"
  assumes "known fault \<and> known possibleWork"
    "\<forall> x. known x \<longrightarrow> productiveLife x"
  shows "productiveLife fault \<and> productiveLife possibleWork"
  using assms by auto

lemma the_johannine_inference_extends_to_every_created_thing_on_the_reading_that_joins_what_was_made_to_life_in_the_word:
  fixes god :: "'kind"
    and made exemplarIsLife :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. x \<noteq> god \<longrightarrow> made x"
    "\<forall> x. made x \<longrightarrow> exemplarIsLife x"
  shows "\<forall> x. x \<noteq> god \<longrightarrow> exemplarIsLife x"
  using assms by auto

lemma lombards_distinction_of_precreation_knowledge_from_natural_existence_applies_to_the_box_in_the_artisans_plan:
  fixes work :: "'kind"
    and planned known natural presentToWisdom :: "'kind \<Rightarrow> bool"
  assumes "planned work"
    "\<forall> w. planned w \<longrightarrow> known w"
    "\<forall> w. planned w \<longrightarrow> \<not> natural w"
    "\<forall> w. known w \<longleftrightarrow> presentToWisdom w"
  shows "presentToWisdom work \<and> \<not> natural work"
  using both_sides_of_the_precreation_question_are_answered_when_the_mode_of_being_is_qualified[where work=work and planned=planned and known=known and natural=natural and presentToWisdom=presentToWisdom, OF assms] by blast

lemma the_exemplar_of_a_created_thing_in_the_divine_intellect_is_divine_life_by_the_identity_of_living_and_understanding:
  fixes work :: "'person"
    and made :: "'person \<Rightarrow> bool"
    and idea :: "'person \<Rightarrow> 'kind"
    and understanding life :: "'kind"
  assumes "\<forall> x. made x \<longrightarrow> idea x = understanding"
    "understanding = life"
    "made work"
  shows "idea work = life"
  using effects_in_the_divine_intellect_are_life[where made=made and idea=idea and divineUnderstanding=understanding and divineLife=life, OF assms(1,2)] assms(3) by blast

lemma the_causal_conservation_of_motion_and_its_intellectual_presence_in_god_belong_to_different_respects:
  fixes movingBody :: "'person"
    and exemplarOf :: "'person \<Rightarrow> 'kind"
    and divineLife :: "'kind"
    and moves sustained :: "'person \<Rightarrow> bool"
    and changes :: "'kind \<Rightarrow> bool"
  assumes "moves movingBody \<and> sustained movingBody"
    "exemplarOf movingBody = divineLife"
    "\<not> changes divineLife"
  shows "(moves movingBody \<and> sustained movingBody) \<and> \<not> changes (exemplarOf movingBody)"
  using assms by auto

lemma the_builder_and_the_house_share_a_formal_account_without_sharing_a_material_mode:
  fixes plan house :: "'kind"
    and formalAccount :: "'kind \<Rightarrow> 'kind"
    and material :: "'kind \<Rightarrow> bool"
  assumes "formalAccount plan = formalAccount house"
    "\<not> material plan \<and> material house"
  shows "\<not> (\<forall> x y. formalAccount x = formalAccount y \<longrightarrow> (material x \<longleftrightarrow> material y))"
  using assms by auto

lemma a_house_can_have_a_higher_mode_in_intelligence_yet_be_more_truly_a_material_house_in_the_finished_work:
  fixes plan work :: "'kind"
    and ranksHigher :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and actualMaterialHouse :: "'kind \<Rightarrow> bool"
  assumes "ranksHigher plan work"
    "\<not> actualMaterialHouse plan \<and> actualMaterialHouse work"
  shows "ranksHigher plan work \<and> actualMaterialHouse work \<and> \<not> (\<forall> x y. ranksHigher x y \<longrightarrow> actualMaterialHouse y \<longrightarrow> actualMaterialHouse x)"
  using assms by auto

lemma knowledge_of_a_defect_does_not_place_the_defect_among_goods_authored_and_kept_in_being_by_god:
  fixes defect :: "'kind"
    and inGod fromGod throughGod authored good known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. inGod x \<longrightarrow> fromGod x \<and> throughGod x"
    "\<forall> x. fromGod x \<longrightarrow> authored x"
    "\<forall> x. throughGod x \<longrightarrow> authored x"
    "\<forall> x. authored x \<longrightarrow> good x"
    "\<not> good defect"
    "known defect"
  shows "known defect \<and> \<not> authored defect \<and> \<not> inGod defect"
  using divine_authorship_restricts_all_three_causal_expressions_without_restricting_knowledge[where fault=defect and inGod=inGod and fromGod=fromGod and throughGod=throughGod and authored=authored and good=good and known=known, OF assms] by blast

lemma a_never_executed_work_is_life_under_intellection_without_having_life_as_an_actual_principle_of_its_production:
  fixes possibleWork :: "'kind"
    and producible produced actuallyPractical purelySpeculative hasAccount :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. actuallyPractical x \<longleftrightarrow> produced x"
    "\<forall> x. \<not> producible x \<longrightarrow> purelySpeculative x"
    "\<forall> x. produced x \<longrightarrow> producible x"
    "producible possibleWork \<and> \<not> produced possibleWork"
    "\<forall> x. producible x \<longrightarrow> hasAccount x"
  shows "hasAccount possibleWork \<and> \<not> actuallyPractical possibleWork"
  using an_unmade_possibility_is_known_under_its_own_account_while_remaining_only_virtually_practical[where alternative=possibleWork and producible=producible and produced=produced and practicalAsToEnd=actuallyPractical and purelySpeculative=purelySpeculative and hasAccount=hasAccount, OF assms] .

end
