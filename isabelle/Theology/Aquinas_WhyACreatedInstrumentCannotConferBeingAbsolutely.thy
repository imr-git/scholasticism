theory Aquinas_WhyACreatedInstrumentCannotConferBeingAbsolutely
  imports Aquinas_WhatIsCreatedAndThatByWhichItExists Aquinas_Creation_By_Ministry Lombard_Angelic_Creation
begin

lemma the_transfer_from_generation_to_a_separate_substance_requires_a_new_premise_about_the_kind_of_likeness_produced:
  fixes higher :: "'person"
    and producesLike originatesImmaterial creates :: "'person \<Rightarrow> bool"
  assumes "producesLike higher"
    "\<forall> x. producesLike x \<longrightarrow> originatesImmaterial x"
    "\<forall> x. originatesImmaterial x \<longrightarrow> creates x"
  shows "(originatesImmaterial higher \<and> creates higher) \<and> ((\<not> creates higher) \<longrightarrow> \<not> (\<forall> x. producesLike x \<longrightarrow> originatesImmaterial x))"
  using assms by blast

lemma ranking_nothing_below_a_contrary_reaches_the_objections_conclusion_only_with_one_scale_of_resistance:
  fixes fireChange creation :: "'kind"
    and required :: "'kind \<Rightarrow> nat"
    and canDo :: "'kind \<Rightarrow> bool"
  assumes "canDo fireChange"
    "required creation < required fireChange"
    "\<forall> x y. canDo y \<longrightarrow> required x < required y \<longrightarrow> canDo x"
  shows "canDo creation \<and> creation \<noteq> fireChange"
  using assms by (metis less_irrefl)

lemma measuring_only_the_effects_size_makes_two_modes_of_production_require_equal_power:
  fixes arising creation :: "'kind"
    and productMagnitude requiredPower :: "'kind \<Rightarrow> nat"
    and measure :: "nat \<Rightarrow> nat"
  assumes "productMagnitude arising = productMagnitude creation"
    "\<forall> x. requiredPower x = measure (productMagnitude x)"
  shows "requiredPower arising = requiredPower creation \<and> \<not> (requiredPower arising < requiredPower creation)"
  using assms by (metis less_irrefl)

lemma a_good_or_bad_angel_may_bring_a_hidden_seed_to_suitable_conditions_without_producing_its_being:
  fixes goodAct evilAct :: "'kind"
    and uses :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and creates :: "'kind \<Rightarrow> bool"
  assumes "(\<exists> s. uses goodAct s) \<and> (\<exists> s. uses evilAct s)"
    "\<forall> a. creates a \<longrightarrow> (\<forall> s. \<not> uses a s)"
  shows "(\<not> creates goodAct \<and> \<not> creates evilAct) \<and> \<not> (\<forall> a. (\<exists> s. uses a s) \<longrightarrow> creates a)"
  using seed_mediation_is_not_creation_from_nothing[where sign=goodAct and uses=uses and createsFromNothing=creates] seed_mediation_is_not_creation_from_nothing[where sign=evilAct and uses=uses and createsFromNothing=creates] assms by blast

lemma communicating_a_determinate_perfection_presupposes_the_being_of_its_recipient:
  fixes mind :: "'person"
    and illumination origination :: "'kind"
    and receives previouslyExists :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives mind illumination"
    "\<forall> x. receives x illumination \<longrightarrow> previouslyExists x illumination"
    "\<forall> x. \<not> previouslyExists x origination"
  shows "(receives mind illumination \<and> previouslyExists mind illumination) \<and> illumination \<noteq> origination"
  using assms by metis

lemma avicennas_distinct_respects_of_intellection_explain_how_one_first_intelligence_can_be_assigned_three_effects:
  fixes towardFirst towardSelf asPossible :: "'kind"
    and lowerMind celestialSoul celestialBody :: "'person"
    and issuesIn :: "'kind \<Rightarrow> 'person"
  assumes "(issuesIn towardFirst = lowerMind \<and> issuesIn towardSelf = celestialSoul) \<and> issuesIn asPossible = celestialBody"
    "(lowerMind \<noteq> celestialSoul \<and> lowerMind \<noteq> celestialBody) \<and> celestialSoul \<noteq> celestialBody"
  shows "(towardFirst \<noteq> towardSelf \<and> towardFirst \<noteq> asPossible) \<and> towardSelf \<noteq> asPossible"
  using assms by metis

lemma an_axe_can_contribute_a_cut_to_the_bench_while_creation_excludes_even_a_subject_for_that_cut:
  fixes axe :: "'person"
    and instrumental :: "'person \<Rightarrow> bool"
    and disposes usesMaterial :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and creates :: "'person \<Rightarrow> bool"
  assumes "instrumental axe"
    "\<forall> a. instrumental a \<longrightarrow> (\<exists> opn. disposes a opn)"
    "\<forall> a opn. disposes a opn \<longrightarrow> (\<exists> m. usesMaterial a m)"
    "\<forall> a m. creates a \<longrightarrow> \<not> usesMaterial a m"
  shows "(\<exists> m. usesMaterial axe m) \<and> (\<forall> a. instrumental a \<longrightarrow> \<not> creates a)"
  using a_dispositive_instrument_needs_a_subject_for_its_proper_operation[where instrumental=instrumental and disposesBy=disposes and usesSubject=usesMaterial, OF assms(2,3)] assms(1,4) by blast

lemma an_action_by_touch_or_motion_has_a_patient_and_therefore_cannot_explain_the_patients_absolute_being:
  fixes actsByBody :: "'kind \<Rightarrow> bool"
    and touches moves presupposes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and creates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. actsByBody a \<longrightarrow> (\<exists> p. touches a p \<or> moves a p)"
    "\<forall> a p. touches a p \<longrightarrow> presupposes a p"
    "\<forall> a p. moves a p \<longrightarrow> presupposes a p"
    "\<forall> a p. creates a \<longrightarrow> \<not> presupposes a p"
  shows "\<forall> a. actsByBody a \<longrightarrow> ((\<exists> p. presupposes a p) \<and> \<not> creates a)"
  using assms by blast

lemma a_human_parent_can_be_the_cause_of_human_nature_in_this_child_without_being_the_cause_of_every_instance_of_that_nature:
  fixes parent child :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and causesInstance :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "human parent"
    "causesInstance parent child"
    "\<forall> x. \<not> causesInstance x x"
  shows "(causesInstance parent child \<and> child \<noteq> parent) \<and> \<not> (\<forall> x. human x \<longrightarrow> causesInstance parent x)"
  using assms by metis

lemma angelic_illumination_can_ground_a_derivative_paternity_without_the_generation_of_a_second_subsistent_form:
  fixes higher lower :: "'person"
    and illuminates requiresBearer receivesPaternalName originatesBeing :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "illuminates higher lower"
    "\<forall> x y. illuminates x y \<longrightarrow> requiresBearer x y"
    "\<forall> x y. illuminates x y \<longrightarrow> receivesPaternalName x y"
    "\<forall> x y. originatesBeing x y \<longrightarrow> \<not> requiresBearer x y"
  shows "(receivesPaternalName higher lower \<and> \<not> originatesBeing higher lower) \<and> \<not> (\<forall> x y. receivesPaternalName x y \<longrightarrow> originatesBeing x y)"
  using assms by blast

lemma a_contrary_can_bind_a_present_capacity_while_absolute_creation_presupposes_no_capacity_to_unbind:
  fixes conversion creation :: "'kind"
    and water :: "'person"
    and restrains capacityIn :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "restrains conversion water"
    "\<forall> a p. restrains a p \<longrightarrow> capacityIn a p"
    "\<forall> p. \<not> capacityIn creation p"
  shows "(capacityIn conversion water \<and> (\<forall> p. \<not> restrains creation p)) \<and> conversion \<noteq> creation"
  using assms by metis

lemma a_faster_heating_of_the_same_finite_product_refutes_measuring_power_by_product_size_alone:
  fixes faster slower :: "'kind"
    and level duration power :: "'kind \<Rightarrow> nat"
  assumes "level faster = level slower"
    "duration faster < duration slower"
    "\<forall> x y. level x = level y \<longrightarrow> duration x < duration y \<longrightarrow> power y < power x"
  shows "power slower < power faster \<and> \<not> (\<forall> x y. level x = level y \<longrightarrow> power x = power y)"
  using assms by (metis less_irrefl)

lemma an_agent_whose_finite_power_presupposes_some_passive_capacity_cannot_create_without_a_subject:
  fixes creature finitePower creates produces :: "'person \<Rightarrow> bool"
    and usesCapacity :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> a. creature a \<longrightarrow> finitePower a"
    "\<forall> a. finitePower a \<longrightarrow> produces a \<longrightarrow> (\<exists> p. usesCapacity a p)"
    "\<forall> a. creates a \<longrightarrow> produces a"
    "\<forall> a p. creates a \<longrightarrow> \<not> usesCapacity a p"
  shows "(\<forall> a. creates a \<longrightarrow> \<not> finitePower a) \<and> (\<forall> a. creature a \<longrightarrow> \<not> creates a)"
  using assms by blast

end
