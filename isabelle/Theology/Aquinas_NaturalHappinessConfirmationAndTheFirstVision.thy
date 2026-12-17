theory Aquinas_NaturalHappinessConfirmationAndTheFirstVision
  imports Aquinas_ThePlaceOfTheAngelsAndTheScopeOfTheirGovernance Lombard_Angelic_Innocence_Arguments Aquinas_TertiaConception
begin

lemma perseverance_in_a_good_received_at_creation_locates_that_good_at_creation_without_yet_deciding_which_beatitude_it_was:
  fixes angel :: "'person"
    and received :: "'kind"
    and continues hasAtOrigin :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and byChoice fixedByNature :: "'person \<Rightarrow> bool"
  assumes "continues angel received \<and> byChoice angel"
    "\<forall> x g. continues x g \<longrightarrow> hasAtOrigin x g"
    "\<not> fixedByNature angel"
  shows "hasAtOrigin angel received \<and> (byChoice angel \<and> \<not> fixedByNature angel)"
  using assms by blast

lemma a_bodys_initial_perfection_implies_an_angels_immediate_fruition_only_if_perfection_is_transferred_under_that_same_description:
  fixes body angel :: "'person"
    and initialPerfect enjoys :: "'person \<Rightarrow> bool"
    and nobler :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "initialPerfect body"
    "nobler angel body"
    "\<forall> x y. nobler x y \<longrightarrow> initialPerfect y \<longrightarrow> initialPerfect x"
    "initialPerfect angel \<longrightarrow> enjoys angel"
  shows "initialPerfect angel \<and> enjoys angel"
  using assms by blast

lemma the_proposed_identification_of_morning_knowledge_with_essential_vision_is_what_yields_initial_glory_from_the_six_days:
  fixes origin :: "'kind"
    and morning inWord byEssence glory :: "'kind \<Rightarrow> bool"
  assumes "morning origin"
    "\<forall> t. morning t \<longrightarrow> inWord t"
    "\<forall> t. inWord t \<longrightarrow> byEssence t"
    "\<forall> t. byEssence t \<longrightarrow> glory t"
  shows "inWord origin \<and> glory origin"
  using assms by blast

lemma an_actual_fall_excludes_initial_confirmation_for_the_fallen_angel_and_refutes_a_universal_claim_of_initial_glory:
  fixes fallen :: "'person"
    and angel falls confirmed initiallyGlorious :: "'person \<Rightarrow> bool"
  assumes "angel fallen \<and> falls fallen"
    "\<forall> x. confirmed x \<longrightarrow> \<not> falls x"
    "\<forall> x. initiallyGlorious x \<longrightarrow> confirmed x"
  shows "(\<not> confirmed fallen \<and> \<not> initiallyGlorious fallen) \<and> \<not> (\<forall> x. angel x \<longrightarrow> initiallyGlorious x)"
  using assms by blast

lemma the_natural_perfections_due_at_creation_can_all_be_present_while_a_further_perfection_due_in_glory_is_still_absent:
  fixes vision :: "'kind"
    and naturalDue finalDue held :: "'kind \<Rightarrow> bool"
  assumes "\<forall> g. naturalDue g \<longrightarrow> held g"
    "finalDue vision"
    "\<not> held vision"
  shows "((\<forall> g. naturalDue g \<longrightarrow> held g) \<and> \<not> (\<forall> g. finalDue g \<longrightarrow> held g)) \<and> \<not> naturalDue vision"
  using present_completeness_for_a_stage_does_not_imply_glorified_completeness[where glory=vision and dueNow=naturalDue and dueForGlory=finalDue and possessed=held] assms by blast

lemma immediate_natural_insight_and_the_absence_of_initial_glory_are_compatible_without_making_a_delay_logically_necessary_for_every_created_intellect:
  fixes angel christ :: "'person"
    and createdIntellect naturalComplete fullGrace graceInAct firstVision :: "'person \<Rightarrow> bool"
  assumes "createdIntellect angel \<and> createdIntellect christ"
    "naturalComplete angel \<and> \<not> firstVision angel"
    "fullGrace christ"
    "graceInAct christ"
    "\<forall> x. fullGrace x \<longrightarrow> graceInAct x \<longrightarrow> firstVision x"
  shows "(naturalComplete angel \<and> \<not> firstVision angel \<and> firstVision christ) \<and> \<not> (\<forall> x. createdIntellect x \<longrightarrow> \<not> firstVision x)"
  using perfect_grace_in_act_furnishes_the_argument_for_vision_at_conception[where firstInstant=christ and gloryLevelGrace=fullGrace and graceInAct=graceInAct and seesEssence=firstVision] assms by blast

lemma natural_innocence_can_supply_the_good_originally_possessed_even_where_certainty_and_consummate_beatitude_are_absent:
  fixes angel :: "'person"
    and natural certain blessed guilty miserable :: "'person \<Rightarrow> bool"
  assumes "natural angel"
    "\<not> certain angel"
    "\<not> guilty angel"
    "\<forall> p. blessed p \<longrightarrow> certain p"
    "\<forall> p. miserable p \<longrightarrow> guilty p"
  shows "natural angel \<and> (\<not> blessed angel \<and> \<not> miserable angel)"
  using an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable[where angel=angel and certain=certain and blessed=blessed and guilty=guilty and miserable=miserable] assms by blast

lemma a_first_germinative_power_and_a_later_visible_plant_refute_the_transfer_of_every_later_perfection_back_to_the_beginning:
  fixes first growth :: "'kind"
    and causalPower visiblePlant :: "'kind \<Rightarrow> bool"
  assumes "causalPower first"
    "\<not> visiblePlant first"
    "visiblePlant growth"
  shows "(causalPower first \<and> \<not> visiblePlant first) \<and> first \<noteq> growth \<and> \<not> (\<forall> t. causalPower t \<longrightarrow> visiblePlant t)"
  using assms by metis

lemma knowing_the_word_and_its_effects_by_a_created_likeness_does_not_supply_the_essential_medium_of_glorious_morning_knowledge:
  fixes origin glory :: "'kind"
    and throughImage seesEssence knowsInWord :: "'kind \<Rightarrow> bool"
  assumes "throughImage origin \<and> \<not> seesEssence origin"
    "seesEssence glory"
    "\<forall> t. throughImage t \<longrightarrow> knowsInWord t"
    "\<forall> t. seesEssence t \<longrightarrow> knowsInWord t"
  shows "(knowsInWord origin \<and> knowsInWord glory) \<and> origin \<noteq> glory \<and> \<not> (\<forall> t. knowsInWord t \<longrightarrow> seesEssence t)"
  using assms by metis

end
