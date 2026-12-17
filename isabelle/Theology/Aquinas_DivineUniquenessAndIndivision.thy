theory Aquinas_DivineUniquenessAndIndivision
  imports Aquinas_UndividedBeingAndNumber
begin

lemma the_argument_from_many_called_gods_requires_a_literal_reading_of_every_title:
  fixes star planet :: "'kind"
    and calledGod divine :: "'kind \<Rightarrow> bool"
  assumes "star \<noteq> planet \<and> calledGod star \<and> calledGod planet"
    "\<forall> k. calledGod k \<longrightarrow> divine k"
  shows "\<exists> x y. divine x \<and> divine y \<and> x \<noteq> y"
  using assms by auto

lemma excluding_both_the_quantitative_and_the_privative_senses_would_rule_out_the_objectors_two_senses_of_one:
  fixes one numerical privative quantitative imperfect :: "bool"
  assumes "one \<longrightarrow> numerical \<or> privative"
    "numerical \<longrightarrow> quantitative"
    "privative \<longrightarrow> imperfect"
    "\<not> quantitative \<and> \<not> imperfect"
  shows "\<not> one"
  using assms by auto

lemma the_shema_confesses_one_lord_and_excludes_two_distinct_strictly_divine_subjects_on_that_reading:
  fixes lord :: "'kind"
    and divine :: "'kind \<Rightarrow> bool"
  assumes "divine lord \<and> (\<forall> k. divine k \<longrightarrow> k = lord)"
  shows "(\<exists> k. divine k) \<and> \<not> (\<exists> x y. divine x \<and> divine y \<and> x \<noteq> y)"
  using assms by auto

lemma one_principle_of_divine_nature_and_individuation_precludes_two_bearers:
  fixes divine :: "'person \<Rightarrow> bool"
    and common :: "'kind"
    and individuator :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. divine p \<longrightarrow> individuator p = common"
    "\<forall> p q. individuator p = individuator q \<longrightarrow> p = q"
  shows "\<forall> p q. divine p \<longrightarrow> divine q \<longrightarrow> p = q"
  using assms by auto

lemma one_common_order_demands_a_primary_uniting_cause_on_the_articles_causal_principle:
  fixes orders ultimate :: "'person \<Rightarrow> bool"
    and coordinated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. orders x \<longrightarrow> orders y \<longrightarrow> x \<noteq> y \<longrightarrow> coordinated x y"
    "\<forall> x y. coordinated x y \<longrightarrow> \<not> ultimate x"
  shows "\<forall> x y. orders x \<longrightarrow> orders y \<longrightarrow> ultimate x \<longrightarrow> x = y"
  using assms by auto

lemma many_objects_of_cult_can_be_named_gods_while_one_alone_satisfies_the_confession:
  fixes lord planet :: "'kind"
    and calledGod divine :: "'kind \<Rightarrow> bool"
  assumes "calledGod planet"
    "planet \<noteq> lord"
    "\<forall> k. divine k \<longleftrightarrow> k = lord"
  shows "calledGod planet \<and> \<not> divine planet \<and> divine lord"
  using assms by auto

lemma negative_predication_can_exclude_a_creaturely_mode_without_predicating_a_defect_of_god:
  fixes god :: "'kind"
    and divided defective :: "'kind \<Rightarrow> bool"
  assumes "\<not> divided god"
    "\<not> defective god"
  shows "\<not> (\<forall> k. \<not> divided k \<longrightarrow> defective k)"
  using assms by auto

lemma a_single_binary_measure_of_absence_of_division_would_leave_no_degrees_of_unity:
  fixes god point :: "'kind"
    and undivided :: "'kind \<Rightarrow> bool"
    and score :: "'kind \<Rightarrow> nat"
  assumes "undivided god \<and> undivided point"
    "\<forall> x y. undivided x \<longrightarrow> undivided y \<longrightarrow> score x = score y"
  shows "\<not> score point < score god"
  using assms(1) assms(2)[rule_format, where x=god and y=point] by simp

lemma the_comparison_with_a_point_requires_degree_of_unity_to_be_determined_by_indivisibility_alone:
  fixes point god :: "'kind"
    and indivisible maximum :: "'kind \<Rightarrow> bool"
  assumes "indivisible point \<and> indivisible god"
    "\<forall> k. indivisible k \<longrightarrow> maximum k"
  shows "maximum point \<and> maximum god"
  using assms by auto

lemma extending_the_rule_about_essential_goodness_to_every_essential_unity_would_make_all_beings_maximally_one:
  fixes being essentiallyOne supremelyOne :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. being k \<longrightarrow> essentiallyOne k"
    "\<forall> k. essentiallyOne k \<longrightarrow> supremelyOne k"
  shows "\<forall> k. being k \<longrightarrow> supremelyOne k"
  using assms by auto

lemma bernards_supremacy_claim_excludes_any_created_instance_ranked_above_trinitarian_unity:
  fixes trinity :: "'kind"
    and calledOne :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "\<forall> k. calledOne k \<longrightarrow> rank k \<le> rank trinity"
  shows "\<not> (\<exists> k. calledOne k \<and> rank trinity < rank k)"
  using assms by (meson not_le)

lemma unrestricted_being_and_complete_indivisibility_give_the_two_conditions_of_supreme_unity:
  fixes god :: "'kind"
    and subsistent contracted actual potentially :: "'kind \<Rightarrow> bool"
  assumes "subsistent god"
    "\<forall> k. contracted k \<longrightarrow> \<not> subsistent k"
    "\<not> potentially god"
    "\<forall> k. actual k \<longrightarrow> potentially k"
  shows "(\<not> actual god \<and> \<not> potentially god) \<and> \<not> contracted god"
  using simplicity_and_unrestricted_act_ground_supreme_unity[where god=god and subsistent=subsistent and contracted=contracted and actuallyDivided=actual and potentiallyDivisible=potentially, OF assms] by blast

lemma the_degree_of_the_opposed_divisibility_can_order_cases_of_actual_indivision:
  fixes first second :: "'kind"
    and undivided :: "'kind \<Rightarrow> bool"
    and potential :: "'kind \<Rightarrow> nat"
  assumes "undivided first \<and> undivided second"
    "potential first < potential second"
  shows "(undivided first \<and> undivided second) \<and> potential first \<noteq> potential second"
  using assms by auto

lemma an_indivisible_accident_whose_being_is_in_a_subject_fails_the_second_condition_for_maximal_unity:
  fixes point :: "'kind"
    and indivisible inSubject subsistent maximum :: "'kind \<Rightarrow> bool"
  assumes "indivisible point \<and> inSubject point"
    "\<forall> k. inSubject k \<longrightarrow> \<not> subsistent k"
    "\<forall> k. maximum k \<longrightarrow> subsistent k"
  shows "indivisible point \<and> \<not> maximum point"
  using assms by auto

lemma a_shared_source_description_does_not_make_every_substance_equally_undivided:
  fixes simple composite :: "'kind"
    and oneBySubstance hasParts :: "'kind \<Rightarrow> bool"
  assumes "oneBySubstance simple \<and> \<not> hasParts simple"
    "oneBySubstance composite \<and> hasParts composite"
  shows "\<not> (\<forall> x y. oneBySubstance x \<longrightarrow> oneBySubstance y \<longrightarrow> (hasParts x \<longleftrightarrow> hasParts y))"
  using assms by auto

end
