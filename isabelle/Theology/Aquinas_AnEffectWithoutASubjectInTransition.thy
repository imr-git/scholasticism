theory Aquinas_AnEffectWithoutASubjectInTransition
  imports Aquinas_WhatFromNothingExcludes
begin

lemma classing_creation_with_a_contradiction_would_exclude_it_from_omnipotence_but_requires_a_further_premise:
  fixes creation contradiction :: "'kind"
    and withinPower violatesFirstPrinciple :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. violatesFirstPrinciple x \<longrightarrow> \<not> withinPower x"
    "violatesFirstPrinciple contradiction"
  shows "\<not> withinPower contradiction \<and> (violatesFirstPrinciple creation \<longrightarrow> \<not> withinPower creation)"
  using assms by blast

lemma identifying_every_production_with_motion_requires_a_preexisting_potential_subject_for_every_product:
  fixes creation :: "'kind"
    and made motion preexisting :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. made x \<longrightarrow> motion x"
    "\<forall> x. motion x \<longrightarrow> preexisting x"
    "\<not> preexisting creation"
  shows "(\<not> motion creation \<and> \<not> made creation) \<and> (\<forall> x. made x \<longrightarrow> preexisting x)"
  using assms by blast

lemma the_prior_stage_of_becoming_requires_a_subject_if_becoming_excludes_being_finished_at_that_stage:
  fixes thing :: "'person"
    and finish :: "'kind"
    and becoming finished sustained :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "finished thing finish"
    "\<forall> p t. finished p t \<longrightarrow> (\<exists> s. earlier s t \<and> becoming p s)"
    "\<forall> p s. becoming p s \<longrightarrow> \<not> finished p s"
    "\<forall> p s. becoming p s \<longrightarrow> sustained p s"
  shows "\<exists> s. earlier s finish \<and> sustained thing s \<and> \<not> finished thing s"
  using assms by blast

lemma an_infinite_intermediate_distance_blocks_creation_only_if_creation_traverses_such_a_distance:
  fixes creation :: "'kind"
    and possible mustTraverse infiniteInterval :: "'kind \<Rightarrow> bool"
  assumes "mustTraverse creation \<and> infiniteInterval creation"
    "\<forall> x. possible x \<longrightarrow> mustTraverse x \<longrightarrow> \<not> infiniteInterval x"
  shows "\<not> possible creation \<and> \<not> (\<forall> x. mustTraverse x \<longrightarrow> possible x)"
  using assms by blast

lemma the_genesis_witness_to_creation_entails_its_possibility_under_the_specified_sense_of_creating:
  fixes heaven earth :: "'kind"
    and createdByGod possible :: "'kind \<Rightarrow> bool"
  assumes "createdByGod heaven \<and> createdByGod earth"
    "\<forall> w. createdByGod w \<longrightarrow> possible w"
  shows "(possible heaven \<and> possible earth) \<and> \<not> (\<forall> w. \<not> createdByGod w)"
  using assms by blast

lemma the_artisan_and_nature_can_each_presuppose_a_material_which_the_universal_cause_cannot_presuppose:
  fixes product wood :: "'kind"
    and createdThing fromIndependent :: "'kind \<Rightarrow> bool"
    and materialFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and usedByArt madeByArt :: "'kind \<Rightarrow> bool"
  assumes "createdThing product"
    "usedByArt wood \<and> \<not> madeByArt wood"
    "\<forall> x. fromIndependent x \<longrightarrow> (\<exists> m. materialFor m x)"
    "\<forall> m x. createdThing x \<longrightarrow> \<not> materialFor m x"
  shows "(usedByArt wood \<and> \<not> madeByArt wood) \<and> (createdThing product \<and> \<not> fromIndependent product)"
  using making_from_matter_cannot_exhaust_universal_production[where createdThing=createdThing and fromMaterial=fromIndependent and independentMaterialFor=materialFor, OF assms(3,4)] assms by blast

lemma the_rule_for_particular_natural_causes_leaves_open_a_different_scope_for_universal_origination:
  fixes making matter :: "'kind"
    and usesSubject particular producesEntire :: "'kind \<Rightarrow> bool"
    and produced :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. particular x \<longrightarrow> usesSubject x"
    "producesEntire making \<and> produced making matter"
    "\<forall> x. producesEntire x \<longrightarrow> \<not> usesSubject x"
  shows "(\<not> particular making \<and> produced making matter) \<and> \<not> (\<forall> x. producesEntire x \<longrightarrow> usesSubject x)"
  using assms by blast

lemma without_a_subject_continuing_in_act_or_in_potency_there_is_no_change_in_the_physical_sense:
  fixes creation :: "'kind"
    and physicallyChanges persistsInAct persistsInPotency compared :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. physicallyChanges x \<longrightarrow> persistsInAct x \<or> persistsInPotency x"
    "\<not> persistsInAct creation \<and> \<not> persistsInPotency creation"
    "compared creation"
  shows "(compared creation \<and> \<not> physicallyChanges creation) \<and> \<not> (\<forall> x. compared x \<longrightarrow> physicallyChanges x)"
  using assms by blast

lemma the_two_directions_of_causal_reference_can_remain_after_motion_is_removed:
  fixes god creature :: "'person"
    and production :: "'kind"
    and source effect :: "'kind \<Rightarrow> 'person"
    and describesMotion :: "'kind \<Rightarrow> bool"
  assumes "source production = god"
    "effect production = creature"
    "god \<noteq> creature"
    "\<not> describesMotion production"
  shows "(source production \<noteq> effect production \<and> \<not> describesMotion production) \<and> (source production = god \<and> effect production = creature)"
  using assms by metis

lemma being_formed_and_having_been_formed_can_coincide_when_the_effect_is_not_a_progressive_motion:
  fixes light word :: "'kind"
    and beingFormed completed precededByMotion :: "'kind \<Rightarrow> bool"
    and causeOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and agent :: "'person"
  assumes "beingFormed light \<and> beingFormed word"
    "\<forall> x. beingFormed x \<longrightarrow> completed x"
    "precededByMotion light \<and> \<not> precededByMotion word"
    "causeOf agent word"
  shows "(completed light \<and> completed word \<and> causeOf agent word) \<and> \<not> (\<forall> x. beingFormed x \<longrightarrow> \<not> completed x) \<and> light \<noteq> word"
  using assms by metis

lemma the_impossibility_of_traversing_an_infinite_interval_excludes_no_effect_produced_without_traversal:
  fixes creation :: "'kind"
    and impededByDistance traverses between :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. impededByDistance x \<longrightarrow> traverses x \<and> between x"
    "\<not> between creation"
  shows "\<not> impededByDistance creation \<and> \<not> (\<exists> x. x = creation \<and> impededByDistance x)"
  using assms by blast

end
