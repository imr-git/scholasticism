theory Aquinas_TheMeasureOfSelfKnowledgeAndItsAct
  imports Aquinas_CognitiveReachAndReflexiveUnderstanding
begin

lemma the_objection_from_finitude_requires_finitude_to_oneself_to_bound_the_thing_absolutely:
  fixes god :: "'kind"
    and comprehendsSelf finiteToSelf absolutelyFinite :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. comprehendsSelf x \<longrightarrow> finiteToSelf x"
    "\<forall> x. finiteToSelf x \<longrightarrow> absolutelyFinite x"
    "\<not> absolutelyFinite god"
  shows "\<not> comprehendsSelf god"
  using assms by auto

lemma the_second_objection_needs_finite_to_the_divine_knower_to_entail_finite_in_reality:
  fixes god :: "'kind"
    and finiteToSelf judgedFinite finiteInReality :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. finiteToSelf x \<longrightarrow> judgedFinite x"
    "\<forall> x. judgedFinite x \<longrightarrow> finiteInReality x"
    "\<not> finiteInReality god"
  shows "\<not> finiteToSelf god"
  using assms by auto

lemma the_first_step_of_augustines_argument_applied_to_the_divine_intellect_yields_self_comprehension:
  fixes god :: "'kind"
    and knowsSelf comprehendsSelf :: "'kind \<Rightarrow> bool"
  assumes "knowsSelf god"
    "\<forall> x. knowsSelf x \<longrightarrow> comprehendsSelf x"
  shows "\<exists> x. x = god \<and> knowsSelf x \<and> comprehendsSelf x"
  using assms by auto

lemma equal_cognitive_power_and_objective_intelligibility_meet_the_criterion_for_complete_self_knowledge:
  fixes god :: "'person"
    and power actual intelligible :: "'person \<Rightarrow> 'kind"
    and comprehends :: "'person \<Rightarrow> bool"
  assumes "power god = actual god"
    "intelligible god = actual god"
    "\<forall> x. power x = intelligible x \<longrightarrow> comprehends x"
  shows "power god = intelligible god \<and> comprehends god"
  using self_comprehension_through_equal_actuality[where god=god and cognitivePower=power and actuality=actual and intelligibility=intelligible, OF assms(1,2)] assms(3)[rule_format, of god] by blast

lemma probable_assent_to_a_demonstrable_proposition_can_fall_short_of_its_proper_knowledge:
  fixes learner :: "'person"
    and subjectKnown predicateKnown combinationKnown proves comprehends assentsProbably :: "'person \<Rightarrow> bool"
  assumes "subjectKnown learner \<and> predicateKnown learner \<and> combinationKnown learner"
    "assentsProbably learner \<and> \<not> proves learner"
    "\<forall> x. comprehends x \<longrightarrow> proves x"
  shows "assentsProbably learner \<and> \<not> comprehends learner"
  using a_judgment_can_include_its_subject_predicate_and_composition_and_still_fall_short_of_demonstration[where learner=learner and seesSubject=subjectKnown and seesPredicate=predicateKnown and seesCombination=combinationKnown and proves=proves and comprehends=comprehends] assms by blast

lemma complete_disclosure_excludes_a_hidden_aspect_without_requiring_exterior_enclosure:
  fixes god :: "'person"
    and aspectOf openToSelf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and encloses :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> f. aspectOf f god \<longrightarrow> openToSelf f god"
    "\<forall> x. x \<noteq> god \<longrightarrow> \<not> encloses x god"
  shows "\<not> (\<exists> f. aspectOf f god \<and> \<not> openToSelf f god) \<and> \<not> (\<exists> x. x \<noteq> god \<and> encloses x god)"
  using assms by auto

lemma the_common_proportion_of_not_exceeding_an_intellect_does_not_transmit_absolute_finitude:
  fixes bounded god :: "'kind"
    and exceedsOwnIntellect finiteInBeing :: "'kind \<Rightarrow> bool"
  assumes "finiteInBeing bounded \<and> \<not> exceedsOwnIntellect bounded"
    "\<not> finiteInBeing god \<and> \<not> exceedsOwnIntellect god"
  shows "\<not> exceedsOwnIntellect bounded \<and> \<not> exceedsOwnIntellect god \<and> \<not> (\<forall> x. \<not> exceedsOwnIntellect x \<longrightarrow> finiteInBeing x)"
  using assms by auto

lemma outward_procession_entails_distinction_only_if_intellection_is_an_outward_operation:
  fixes act substance :: "'kind"
    and proceedsFrom externalTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proceedsFrom act substance"
    "\<forall> x y. proceedsFrom x y \<longrightarrow> externalTo x y"
    "\<forall> x y. externalTo x y \<longrightarrow> x \<noteq> y"
  shows "act \<noteq> substance"
  using assms by auto

lemma ranking_all_reflection_as_secondary_would_demote_the_knowledge_of_god_under_the_proposed_identity:
  fixes god act :: "'kind"
    and objectOfReflection secondary :: "'kind \<Rightarrow> bool"
  assumes "god = act"
    "objectOfReflection act"
    "\<forall> x. objectOfReflection x \<longrightarrow> secondary x"
  shows "secondary god"
  using assms by auto

lemma the_regress_objection_depends_on_each_step_of_reflection_having_a_fresh_object:
  fixes act :: "'kind"
    and objectOf :: "'kind \<Rightarrow> 'kind"
    and intellectualAct :: "'kind \<Rightarrow> bool"
  assumes "intellectualAct act"
    "\<forall> x. intellectualAct x \<longrightarrow> objectOf x \<noteq> x"
  shows "\<not> (objectOf act = act)"
  using assms by auto

lemma identity_of_being_wisdom_and_understanding_yields_one_substance_by_transitivity:
  fixes being wisdom understanding substance :: "'kind"
  assumes "being = wisdom"
    "wisdom = understanding"
    "being = substance"
  shows "understanding = substance"
  using assms by auto

lemma the_augustinian_argument_excludes_begotten_wisdom_as_an_external_source_of_the_fathers_wisdom:
  fixes borrowedWisdom dependentBeing generatedByWisdom createdByWisdom :: "bool"
  assumes "borrowedWisdom \<longrightarrow> dependentBeing"
    "dependentBeing \<longrightarrow> generatedByWisdom \<or> createdByWisdom"
    "\<not> generatedByWisdom \<and> \<not> createdByWisdom"
  shows "\<not> dependentBeing \<and> \<not> borrowedWisdom"
  using wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode[OF assms(1,2)] assms(3) by blast

lemma the_identity_of_knower_known_species_and_act_excludes_a_second_completion_of_the_divine_substance:
  fixes act substance intellect species objectKnown :: "'kind"
    and potentialTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "act \<noteq> substance \<longrightarrow> potentialTo substance act"
    "\<forall> f. \<not> potentialTo substance f"
    "intellect = substance"
    "species = intellect"
    "objectKnown = substance"
  shows "act = substance \<and> species = act \<and> objectKnown = intellect"
  using the_divine_act_of_understanding_is_substance[where intellectAct=act and substance=substance and potentialTo=potentialTo, OF assms(1,2)] assms(3,4,5) by simp

lemma an_immanent_operation_defeats_the_rule_that_every_operation_exits_its_agent:
  fixes thought :: "'kind"
    and operation immanent exitsAgent :: "'kind \<Rightarrow> bool"
  assumes "operation thought \<and> immanent thought"
    "\<forall> x. immanent x \<longrightarrow> \<not> exitsAgent x"
  shows "\<not> (\<forall> x. operation x \<longrightarrow> exitsAgent x)"
  using assms by auto

lemma the_secondary_status_of_a_nonsubsisting_act_does_not_apply_by_the_same_rule_to_a_subsisting_act:
  fixes humanAct divineAct :: "'kind"
    and subsists secondaryOnThisGround :: "'kind \<Rightarrow> bool"
  assumes "\<not> subsists humanAct \<and> subsists divineAct"
    "\<forall> x. secondaryOnThisGround x \<longleftrightarrow> \<not> subsists x"
  shows "secondaryOnThisGround humanAct \<and> \<not> secondaryOnThisGround divineAct"
  using assms by auto

lemma every_finite_iteration_of_reflection_has_the_same_object_at_the_fixed_divine_act:
  fixes divineAct :: "'kind"
    and objectOf :: "'kind \<Rightarrow> 'kind"
    and referentAt :: "nat \<Rightarrow> 'kind"
  assumes "referentAt 0 = divineAct"
    "\<forall> n. referentAt (n + 1) = objectOf (referentAt n)"
    "objectOf divineAct = divineAct"
  shows "\<forall> n. referentAt n = divineAct"
  proof
  fix n
  show "referentAt n = divineAct"
  proof (induction n)
    case 0 show ?case using assms(1) .
  next
    case (Suc n)
    have step: "referentAt (Suc n) = objectOf (referentAt n)" using assms(2)[rule_format, of n] by simp
    show ?case using step Suc.IH assms(3) by metis
  qed
qed

end
