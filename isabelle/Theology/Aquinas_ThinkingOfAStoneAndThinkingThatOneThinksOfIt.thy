theory Aquinas_ThinkingOfAStoneAndThinkingThatOneThinksOfIt
  imports Aquinas_TheBelieversAwarenessOfFaithAndThePhysiciansReasonForGivingMedicine
begin

lemma what_is_an_act_in_one_intellection_can_be_the_object_of_a_different_intellection:
  fixes stone first reflection :: "'item"
    and attends :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "attends first stone"
    "attends reflection first"
    "first \<noteq> stone"
  shows "(attends first stone \<and> first \<noteq> stone) \<and> (\<exists> a. attends a first) \<and> \<not> (\<forall> x y. attends x y \<longrightarrow> \<not> (\<exists> z. attends z x))"
  using assms by blast

lemma an_obligation_to_have_the_next_reflection_already_completed_would_preclude_a_last_actual_reflection:
  fixes level :: "nat"
    and completed :: "nat \<Rightarrow> bool"
  assumes "completed level \<and> \<not> completed (level+1)"
  shows "\<not> (\<forall> n. completed n \<longrightarrow> completed (n+1)) \<and> (\<exists> n. completed n \<and> \<not> completed (n+1))"
  using assms by blast

lemma sight_and_common_sense_can_have_different_roles_with_respect_to_one_visual_act:
  fixes sight commonSense :: "'faculty"
    and colour seeing :: "'object"
    and apprehends :: "'faculty \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "apprehends sight colour"
    "\<not> apprehends sight seeing \<and> apprehends commonSense seeing"
  shows "(\<exists> f. apprehends f seeing) \<and> sight \<noteq> commonSense \<and> colour \<noteq> seeing"
  using assms by blast

lemma the_remembered_act_of_understanding_presupposes_reflexive_knowledge_in_augustines_argument_for_mutual_comprehension:
  fixes subjectMatter :: "'object"
    and understands wills :: "'object \<Rightarrow> bool"
    and understandingOf willingOf :: "'object \<Rightarrow> 'act"
    and knowsAct remembersAct :: "'act \<Rightarrow> bool"
  assumes "understands subjectMatter"
    "\<forall> x. understands x \<longrightarrow> knowsAct (understandingOf x)"
    "\<forall> x. wills x \<longrightarrow> knowsAct (willingOf x)"
    "\<forall> t. knowsAct t \<longrightarrow> remembersAct t"
  shows "(knowsAct (understandingOf subjectMatter) \<and> remembersAct (understandingOf subjectMatter)) \<and> (\<forall> x. wills x \<longrightarrow> remembersAct (willingOf x))"
  proof -
  note h = self_knowledge_of_understanding_and_willing_gives_memory_of_both_kinds_of_act[where understands=understands and wills=wills and understandingOf=understandingOf and willingOf=willingOf and knowsAct=knowsAct and remembersAct=remembersAct, OF assms(2-4)]
  show ?thesis using h assms(1,2) by blast
qed

lemma the_house_being_built_and_the_intellect_in_act_exhibit_different_subjects_of_perfection:
  fixes builder house thinker :: "'thing"
    and building thinking :: "'act"
    and perfects :: "'act \<Rightarrow> 'thing \<Rightarrow> bool"
    and performer :: "'act \<Rightarrow> 'thing"
  assumes "performer building = builder \<and> perfects building house"
    "house \<noteq> builder"
    "performer thinking = thinker \<and> perfects thinking thinker"
  shows "(\<exists> a x. perfects a x \<and> x \<noteq> performer a) \<and> perfects thinking (performer thinking) \<and> \<not> (\<forall> a x. perfects a x \<longrightarrow> x \<noteq> performer a)"
  using assms by metis

lemma divine_identity_and_angelic_joint_understanding_do_not_entail_the_same_identity_of_essence_and_operation:
  fixes divineEssence divineAct angelEssence angelAct :: "'item"
    and jointlyKnown :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "divineEssence = divineAct"
    "jointlyKnown angelEssence angelAct \<and> angelEssence \<noteq> angelAct"
  shows "divineEssence = divineAct \<and> (\<exists> x y. jointlyKnown x y \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. jointlyKnown x y \<longrightarrow> x = y)"
  using assms by blast

lemma the_stone_precedes_reflection_on_knowing_it_and_through_that_reflection_precedes_knowledge_of_the_faculty:
  fixes stone act intellect :: "'item"
    and prior :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "prior stone act"
    "prior act intellect"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior stone intellect \<and> \<not> prior intellect stone \<and> stone \<noteq> intellect"
  proof -
  note h = the_external_object_is_prior_to_the_faculty_in_reflection[where thing=stone and act=act and intellect=intellect and knownBefore=prior, OF assms(1-3)]
  show ?thesis using h assms(4) by blast
qed

lemma an_intellectual_act_can_be_in_the_scope_of_being_and_truth_without_being_the_first_object_of_human_thought:
  fixes stone act :: "'item"
    and intelligible first :: "'item \<Rightarrow> bool"
  assumes "intelligible stone \<and> first stone"
    "intelligible act \<and> \<not> first act"
  shows "(intelligible stone \<and> intelligible act) \<and> stone \<noteq> act \<and> \<not> (\<forall> x. intelligible x \<longrightarrow> first x)"
  using assms by blast

lemma a_further_reflection_is_always_available_without_requiring_infinitely_many_acts_in_any_one_completed_sequence:
  fixes exhausts :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. exhausts n \<longrightarrow> (\<forall> m. \<not> n < m)"
  shows "(\<forall> n::nat. n < n+1) \<and> \<not> (\<exists> n. exhausts n)"
  proof -
  note h = each_finite_step_in_a_distinct_enumeration_leaves_a_further_step_while_the_extension_rule_holds_at_every_step[where exhausts=exhausts, OF assms]
  show ?thesis using h by simp
qed

lemma a_condition_imposed_by_material_reception_cannot_alone_exclude_an_immaterial_act_of_reflection:
  fixes sight intellect :: "'power"
    and usesOrgan knowsOwnAct :: "'power \<Rightarrow> bool"
  assumes "usesOrgan sight"
    "\<forall> p. usesOrgan p \<longrightarrow> \<not> knowsOwnAct p"
    "knowsOwnAct intellect"
  shows "(\<not> knowsOwnAct sight \<and> \<not> usesOrgan intellect) \<and> \<not> (\<forall> p. \<not> knowsOwnAct p)"
  using assms by blast

end
