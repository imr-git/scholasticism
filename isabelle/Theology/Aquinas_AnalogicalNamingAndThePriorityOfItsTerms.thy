theory Aquinas_AnalogicalNamingAndThePriorityOfItsTerms
  imports Aquinas_ProperNamesUnderDistinctConceptions
begin

lemma the_objectors_transfer_from_order_among_words_to_order_among_agents_requires_a_bridge:
  fixes firstAgent :: "'kind"
    and primaryAgent univocalAgent :: "'kind \<Rightarrow> bool"
    and lexicalPriority :: "bool"
  assumes "lexicalPriority"
    "primaryAgent firstAgent"
    "\<forall> k. lexicalPriority \<longrightarrow> primaryAgent k \<longrightarrow> univocalAgent k"
  shows "univocalAgent firstAgent"
  using assms by auto

lemma the_image_in_genesis_excludes_equivocation_but_univocity_needs_a_binary_division:
  fixes likeness pureEquivocation univocal :: "bool"
  assumes "likeness"
    "pureEquivocation \<longrightarrow> \<not> likeness"
    "pureEquivocation \<or> univocal"
  shows "univocal"
  using assms by auto

lemma the_measure_argument_assumes_the_first_measure_is_homogeneous_with_every_object_measured:
  fixes god creature :: "'person"
    and measures sameGenus commonPredicate :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "measures god creature"
    "\<forall> x y. measures x y \<longrightarrow> sameGenus x y"
    "\<forall> x y. sameGenus x y \<longrightarrow> commonPredicate x y"
  shows "commonPredicate god creature"
  using assms by auto

lemma a_difference_in_the_category_of_wisdom_excludes_identity_of_its_account:
  fixes creaturely divine :: "'kind"
    and quality :: "'kind \<Rightarrow> bool"
  assumes "quality creaturely"
    "\<not> quality divine"
  shows "creaturely \<noteq> divine"
  using assms by auto

lemma lack_of_a_common_genus_excludes_a_generic_univocal_predicate_without_deciding_whether_senses_are_related:
  fixes god creature :: "'person"
    and sameGenus univocal :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> sameGenus god creature"
    "\<forall> x y. univocal x y \<longrightarrow> sameGenus x y"
  shows "\<not> univocal god creature"
  using assms by auto

lemma ordered_but_unequal_senses_rule_out_both_pure_equivocation_and_univocity:
  fixes god creature :: "'person"
    and divine creaturely :: "'kind"
    and causedBy adequate :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and ordered :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and univocal equivocal :: "bool"
  assumes "causedBy creature god"
    "\<forall> x y. causedBy x y \<longrightarrow> ordered creaturely divine"
    "\<not> adequate creature god"
    "divine = creaturely \<longrightarrow> adequate creature god"
    "univocal \<longrightarrow> divine = creaturely"
    "equivocal \<longrightarrow> \<not> ordered creaturely divine"
  shows "\<not> univocal \<and> \<not> equivocal"
  using analogy_has_a_common_ground_and_different_senses[where creator=god and creature=creature and divineSense=divine and createdSense=creaturely and effectOf=causedBy and orderedTo=ordered and adequate=adequate, OF assms(1,2,3,4)] assms(5,6) by blast

lemma a_common_focal_term_and_a_direct_relation_are_two_patterns_of_analogy:
  fixes medicine urine animal :: "'kind"
    and causesHealth signifiesHealth ordered :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "causesHealth medicine animal \<and> signifiesHealth urine animal"
    "\<forall> x y. causesHealth x y \<longrightarrow> ordered x y"
    "\<forall> x y. signifiesHealth x y \<longrightarrow> ordered x y"
  shows "(\<exists> k. ordered medicine k \<and> ordered urine k) \<and> ordered medicine animal"
  using assms(1) assms(2)[rule_format, of medicine animal] assms(3)[rule_format, of urine animal] by blast

lemma a_member_of_a_species_cannot_be_the_efficient_source_of_every_member_if_self_causation_is_excluded:
  fixes parent :: "'person"
    and member :: "'person \<Rightarrow> bool"
    and causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "member parent"
    "\<not> causes parent parent"
  shows "\<not> (\<forall> x. member x \<longrightarrow> causes parent x)"
  using assms by auto

lemma creaturely_likeness_to_god_does_not_put_the_two_in_one_genus:
  fixes creature god :: "'person"
    and resembles sameGenus :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "resembles creature god"
    "\<not> sameGenus creature god"
  shows "\<not> (\<forall> x y. resembles x y \<longrightarrow> sameGenus x y)"
  using assms by auto

lemma the_homogeneity_rule_for_a_proportionate_measure_has_no_instance_for_the_first_measure_as_such:
  fixes god creature :: "'person"
    and measures proportionate homogeneous :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "measures god creature"
    "\<not> proportionate god creature"
    "\<forall> x y. proportionate x y \<longrightarrow> homogeneous x y"
  shows "(\<exists> x y. measures x y \<and> \<not> proportionate x y) \<and> (\<forall> x y. proportionate x y \<longrightarrow> homogeneous x y)"
  using assms by auto

lemma both_contraries_can_exclude_univocity_while_analogy_excludes_pure_equivocation:
  fixes differentAccount ordered univocal pureEquivocation :: "bool"
  assumes "differentAccount"
    "univocal \<longrightarrow> \<not> differentAccount"
    "ordered"
    "pureEquivocation \<longrightarrow> \<not> ordered"
  shows "\<not> univocal \<and> \<not> pureEquivocation"
  using assms by auto

lemma priority_of_created_knowledge_yields_priority_of_naming_under_the_rule_that_names_follow_concepts:
  fixes creature god :: "'person"
    and knownBefore namedBefore :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knownBefore creature god"
    "\<forall> x y. knownBefore x y \<longrightarrow> namedBefore x y"
  shows "namedBefore creature god"
  using assms by auto

lemma the_metaphorical_priority_of_lion_and_stone_extends_to_all_names_only_by_an_extra_generalization:
  fixes goodness :: "'kind"
    and drawnFromCreature metaphorical creatureFirst :: "'kind \<Rightarrow> bool"
  assumes "drawnFromCreature goodness"
    "\<forall> n. drawnFromCreature n \<longrightarrow> metaphorical n"
    "\<forall> n. metaphorical n \<longrightarrow> creatureFirst n"
  shows "creatureFirst goodness"
  using assms by auto

lemma the_medicine_analogy_yields_secondary_predication_only_for_a_purely_causal_name:
  fixes good :: "'kind"
    and divineUse onlyCausal secondary :: "'kind \<Rightarrow> bool"
  assumes "divineUse good"
    "\<forall> n. divineUse n \<longrightarrow> onlyCausal n"
    "\<forall> n. onlyCausal n \<longrightarrow> secondary n"
  shows "secondary good"
  using assms by auto

lemma ephesians_orders_every_participated_fatherhood_to_the_father_on_the_reading_of_the_contrary:
  fixes father :: "'person"
    and participated :: "'person \<Rightarrow> bool"
    and namedFrom prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. participated p \<longrightarrow> namedFrom p father"
    "\<forall> p q. namedFrom p q \<longrightarrow> prior q p"
  shows "\<forall> p. participated p \<longrightarrow> prior father p"
  using assms by auto

lemma definitions_of_secondary_health_terms_refer_to_the_health_of_the_animal:
  fixes medicine sign animal :: "'kind"
    and definitionUses prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "definitionUses medicine animal \<and> definitionUses sign animal"
    "\<forall> x y. definitionUses x y \<longrightarrow> prior y x"
  shows "prior animal medicine \<and> prior animal sign"
  using assms by auto

lemma two_opposite_priorities_hold_together_for_the_same_name_of_a_pure_perfection:
  fixes god creature :: "'person"
    and good :: "'kind"
    and proper :: "'kind \<Rightarrow> bool"
    and flows learned priorReality priorNaming :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proper good"
    "\<forall> n. proper n \<longrightarrow> flows creature god n"
    "\<forall> n. proper n \<longrightarrow> learned god creature n"
    "\<forall> x y n. flows x y n \<longrightarrow> priorReality y x n"
    "\<forall> x y n. learned x y n \<longrightarrow> priorNaming y x n"
  shows "priorReality god creature good \<and> priorNaming creature god good"
  using opposed_priorities_of_reality_and_naming[where god=god and creature=creature and properName=proper and flowsFrom=flows and learnedFrom=learned and priorInReality=priorReality and priorInNaming=priorNaming, OF assms(2,3,4,5), rule_format, where n=good] assms(1) by blast

lemma a_priority_in_imposition_can_be_conceded_together_with_reverse_priority_in_perfection:
  fixes good :: "'kind"
    and creatureFirstNamed godFirstInReality :: "'kind \<Rightarrow> bool"
  assumes "creatureFirstNamed good \<and> godFirstInReality good"
  shows "\<not> (\<forall> n. creatureFirstNamed n \<longrightarrow> \<not> godFirstInReality n)"
  using assms by auto

lemma a_metaphor_and_a_perfection_name_need_not_have_the_same_order_in_reality:
  fixes lion good :: "'kind"
    and borrowed creatureFirst :: "'kind \<Rightarrow> bool"
  assumes "borrowed lion \<and> creatureFirst lion"
    "borrowed good \<and> \<not> creatureFirst good"
  shows "(\<exists> n. borrowed n \<and> creatureFirst n) \<and> \<not> (\<forall> n. borrowed n \<longrightarrow> creatureFirst n)"
  using assms by auto

lemma the_argument_from_healthy_medicine_needs_causation_to_exhaust_the_name:
  fixes goodness :: "'kind"
    and causal intrinsic onlyCausal :: "'kind \<Rightarrow> bool"
  assumes "causal goodness \<and> intrinsic goodness"
    "\<forall> n. onlyCausal n \<longrightarrow> \<not> intrinsic n"
  shows "causal goodness \<and> \<not> onlyCausal goodness"
  using assms by auto

end
