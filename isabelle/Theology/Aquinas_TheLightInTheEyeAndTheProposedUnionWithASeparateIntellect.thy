theory Aquinas_TheLightInTheEyeAndTheProposedUnionWithASeparateIntellect
  imports Aquinas_RememberingSorrowWithJoyAndKnowingAnActOfWill
begin

lemma the_minds_way_of_reaching_an_incorporeal_object_does_not_by_itself_range_over_every_incorporeal_object:
  fixes mind angel :: "'object"
    and incorporeal reached :: "'object \<Rightarrow> bool"
  assumes "incorporeal mind \<and> reached mind"
    "incorporeal angel \<and> \<not> reached angel"
  shows "(\<exists> x. incorporeal x \<and> reached x) \<and> \<not> (\<forall> x. incorporeal x \<longrightarrow> reached x) \<and> mind \<noteq> angel"
  using assms by blast

lemma resemblance_in_being_immaterial_does_not_supply_a_representing_form_of_every_immaterial_object:
  fixes stone angel :: "'object"
    and sharesImmateriality represented :: "'object \<Rightarrow> bool"
  assumes "sharesImmateriality angel \<and> \<not> sharesImmateriality stone"
    "represented stone \<and> \<not> represented angel"
  shows "\<not> (\<forall> x. sharesImmateriality x \<longrightarrow> represented x) \<and> \<not> (\<forall> x. represented x \<longrightarrow> sharesImmateriality x)"
  using assms by blast

lemma freedom_from_organic_damage_does_not_supply_every_proportion_needed_for_intellectual_reception:
  fixes superior :: "'object"
    and damages proportioned directlyGrasped :: "'object \<Rightarrow> bool"
  assumes "\<not> damages superior"
    "\<not> proportioned superior"
    "\<forall> x. directlyGrasped x \<longrightarrow> proportioned x"
  shows "(\<not> damages superior \<and> \<not> directlyGrasped superior) \<and> \<not> (\<forall> x. \<not> damages x \<longrightarrow> directlyGrasped x)"
  using assms by blast

lemma an_intrinsically_intelligible_object_can_have_a_knower_even_if_this_human_does_not_grasp_it:
  fixes human spirit :: "'being"
    and knows :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "knows spirit spirit"
    "\<not> knows human spirit"
  shows "(\<exists> x. knows x spirit) \<and> \<not> (\<forall> s. (\<exists> x. knows x s) \<longrightarrow> knows human s)"
  using assms by blast

lemma one_sensory_mechanism_can_reach_two_classes_of_bodies_without_an_image_for_every_intelligible:
  fixes earth sky spirit :: "'object"
    and visible affectsEye imaged knownByAbstraction :: "'object \<Rightarrow> bool"
  assumes "affectsEye earth \<and> affectsEye sky"
    "\<forall> x. affectsEye x \<longrightarrow> visible x"
    "\<not> imaged spirit"
    "\<forall> x. knownByAbstraction x \<longrightarrow> imaged x"
  shows "(visible earth \<and> visible sky) \<and> \<not> knownByAbstraction spirit"
  using assms by blast

lemma the_heavenly_location_in_matthew_supplies_the_subject_to_which_aquinas_applies_wisdoms_question:
  fixes angel :: "'being"
    and heavenly seenByUnaidedInquiry seesFather :: "'being \<Rightarrow> bool"
  assumes "heavenly angel \<and> seesFather angel"
    "\<forall> x. heavenly x \<longrightarrow> \<not> seenByUnaidedInquiry x"
  shows "(seesFather angel \<and> \<not> seenByUnaidedInquiry angel) \<and> \<not> (\<forall> x. seesFather x \<longrightarrow> seenByUnaidedInquiry x)"
  using assms by blast

lemma the_requirement_of_a_phantasm_limits_the_direct_knowledge_of_subsistent_forms_in_the_embodied_state:
  fixes angel :: "'object"
    and direct abstractable separate :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. direct x \<longrightarrow> abstractable x"
    "separate angel"
    "\<forall> x. separate x \<longrightarrow> \<not> abstractable x"
  shows "\<not> direct angel \<and> \<not> (\<forall> x. separate x \<longrightarrow> direct x)"
  proof -
  note h = present_natural_cognition_does_not_grasp_a_separate_essence_directly[where angel=angel and directlyGrasped=direct and abstractableFromImage=abstractable and separateEssence=separate, OF assms]
  show ?thesis using h assms(2) by blast
qed

lemma averroess_partial_and_complete_conjunction_depend_on_different_quantifiers_over_theoretical_intelligibles:
  fixes achieved outstanding :: "'intelligible"
    and realized :: "'intelligible \<Rightarrow> bool"
    and complete partialUnion :: "bool"
  assumes "realized achieved \<and> \<not> realized outstanding"
    "(\<exists> x. realized x) \<longrightarrow> partialUnion"
    "complete \<longrightarrow> (\<forall> x. realized x)"
  shows "partialUnion \<and> \<not> complete \<and> achieved \<noteq> outstanding"
  using assms by blast

lemma joint_contribution_to_an_inference_does_not_identify_an_intelligible_premise_as_a_literal_tool:
  fixes premise agent :: "'factor"
    and conclusion :: "'result"
    and contributes :: "'factor \<Rightarrow> 'result \<Rightarrow> bool"
    and literalTool :: "'factor \<Rightarrow> bool"
  assumes "contributes premise conclusion \<and> contributes agent conclusion"
    "\<not> literalTool premise"
  shows "(contributes premise conclusion \<and> contributes agent conclusion) \<and> \<not> (\<forall> f. contributes f conclusion \<longrightarrow> literalTool f)"
  using assms by blast

lemma attributing_the_act_to_the_person_on_both_accounts_leaves_open_its_attribution_to_the_possible_intellect:
  fixes first second :: "'account"
    and personByAgent possibleByAgent :: "'account \<Rightarrow> bool"
  assumes "personByAgent first \<and> personByAgent second"
    "possibleByAgent first \<and> \<not> possibleByAgent second"
  shows "(personByAgent first \<and> personByAgent second) \<and> first \<noteq> second \<and> \<not> (\<forall> h. personByAgent h \<longrightarrow> possibleByAgent h)"
  using assms by blast

lemma formal_attribution_of_this_persons_thinking_requires_a_principle_informing_that_person:
  fixes person principle externalAgent :: "'being"
    and thinking :: "'act"
    and acts :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
    and firstBy :: "'being \<Rightarrow> 'act \<Rightarrow> 'being"
    and informs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "acts person thinking"
    "firstBy person thinking = principle"
    "\<forall> x t. acts x t \<longrightarrow> informs (firstBy x t) x"
    "\<not> informs externalAgent person"
  shows "informs principle person \<and> principle \<noteq> externalAgent"
  proof -
  note h = the_first_principle_of_this_persons_thinking_informs_the_same_subject_to_which_the_act_is_attributed[where person=person and intellect=principle and thinking=thinking and acts=acts and firstBy=firstBy and informs=informs, OF assms(1-3)]
  show ?thesis using h assms(4) by blast
qed

lemma seeing_by_the_suns_light_does_not_give_the_observer_the_suns_own_operation:
  fixes eye sun :: "'agent"
    and receivesLight seesColours exercisesSolarPower :: "'agent \<Rightarrow> bool"
  assumes "receivesLight eye"
    "\<forall> x. receivesLight x \<longrightarrow> seesColours x"
    "exercisesSolarPower sun \<and> \<not> exercisesSolarPower eye"
  shows "(seesColours eye \<and> \<not> exercisesSolarPower eye) \<and> eye \<noteq> sun \<and> \<not> (\<forall> x. receivesLight x \<longrightarrow> exercisesSolarPower x)"
  using assms by blast

lemma every_material_intelligible_may_be_known_while_an_object_of_the_separate_agents_full_power_remains_outside_that_class:
  fixes separate :: "'object"
    and material inWiderRange acquired :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. material x \<longrightarrow> acquired x"
    "inWiderRange separate \<and> \<not> acquired separate"
  shows "(\<forall> x. material x \<longrightarrow> acquired x) \<and> \<not> material separate \<and> \<not> (\<forall> x. inWiderRange x \<longrightarrow> acquired x)"
  using assms by blast

lemma a_human_end_available_to_each_person_capable_of_virtue_cannot_require_an_unattainable_complete_natural_science_for_one_of_them:
  fixes learner :: "'human"
    and capableOfVirtue canBeHappy canKnowAllMaterial :: "'human \<Rightarrow> bool"
  assumes "capableOfVirtue learner"
    "\<forall> p. capableOfVirtue p \<longrightarrow> canBeHappy p"
    "\<not> canKnowAllMaterial learner"
  shows "canBeHappy learner \<and> \<not> (\<forall> p. canBeHappy p \<longrightarrow> canKnowAllMaterial p)"
  using assms by blast

lemma aristotles_account_of_happiness_from_excellent_contemplation_requires_an_extra_premise_for_the_claim_of_conjunction:
  fixes contemplation :: "'act"
    and wise excellent happyActivity completeConjunction :: "'act \<Rightarrow> bool"
  assumes "wise contemplation \<and> excellent contemplation"
    "\<forall> a. wise a \<longrightarrow> excellent a \<longrightarrow> happyActivity a"
    "\<not> completeConjunction contemplation"
  shows "happyActivity contemplation \<and> \<not> (\<forall> a. happyActivity a \<longrightarrow> completeConjunction a)"
  using assms by blast

lemma the_agent_and_the_possible_intellect_have_one_range_under_active_and_receptive_descriptions:
  fixes angel :: "'object"
    and images madeActual received :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. madeActual x \<longrightarrow> images x"
    "\<forall> x. received x \<longrightarrow> madeActual x"
    "\<not> images angel"
  shows "\<not> madeActual angel \<and> \<not> received angel"
  using assms by blast

lemma knowing_an_incorporeal_mind_as_oneself_does_not_determine_every_other_separate_substance_in_its_own_species:
  fixes first second :: "'model"
    and selfAccount angelAccount :: "'model \<Rightarrow> 'form"
  assumes "selfAccount first = selfAccount second"
    "angelAccount first \<noteq> angelAccount second"
  shows "\<not> (\<exists> f. (\<forall> m. f (selfAccount m) = angelAccount m))"
  using assms by metis

lemma possessing_a_representative_likeness_of_a_stone_does_not_make_the_mind_naturally_a_stone:
  fixes stone angel :: "'object"
    and likeInNature hasRepresentation knows :: "'object \<Rightarrow> bool"
  assumes "hasRepresentation stone \<and> \<not> likeInNature stone"
    "likeInNature angel \<and> \<not> hasRepresentation angel"
    "\<forall> x. hasRepresentation x \<longrightarrow> knows x"
  shows "(knows stone \<and> \<not> likeInNature stone) \<and> \<not> (\<forall> x. likeInNature x \<longrightarrow> hasRepresentation x)"
  using assms by blast

lemma excluding_damage_leaves_open_failure_of_the_proportion_between_an_object_and_a_receptive_power:
  fixes canReceive proportion damage :: "bool"
  assumes "canReceive \<longrightarrow> proportion"
    "\<not> proportion"
    "\<not> damage"
  shows "\<not> canReceive \<and> \<not> damage \<and> \<not> (\<not> damage \<longrightarrow> canReceive)"
  using assms by blast

lemma a_separate_knowers_own_end_can_be_fulfilled_without_humans_knowing_its_essence:
  fixes spirit human :: "'being"
    and knows :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and realizesEnd futile :: "'being \<Rightarrow> bool"
  assumes "knows spirit spirit"
    "\<not> knows human spirit"
    "realizesEnd spirit"
    "\<forall> s. futile s \<longrightarrow> \<not> realizesEnd s"
  shows "(\<exists> k. knows k spirit) \<and> \<not> futile spirit \<and> \<not> (\<forall> s. \<not> knows human s \<longrightarrow> futile s)"
  using assms by blast

lemma sharing_the_mechanism_of_sight_for_heavenly_and_terrestrial_bodies_does_not_supply_a_phantasm_for_an_angel:
  fixes sun stone angel :: "'object"
    and affectsEye hasPhantasm abstracted :: "'object \<Rightarrow> bool"
  assumes "affectsEye sun"
    "affectsEye stone \<and> hasPhantasm stone"
    "\<not> hasPhantasm angel"
    "\<forall> x. abstracted x \<longrightarrow> hasPhantasm x"
  shows "(affectsEye sun \<and> affectsEye stone) \<and> \<not> abstracted angel \<and> stone \<noteq> angel"
  using assms by blast

end
