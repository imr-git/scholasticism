theory Aquinas_ThreePersonsOfOneEssenceAndTheGrammarOfOrigin
  imports Aquinas_OneEssenceAndTheOpposedPersonalRelations
begin

lemma reading_the_synods_plural_substance_as_plural_divine_essences_would_conflict_with_one_essence:
  fixes expression :: "'kind"
    and countedEssences :: "'kind \<Rightarrow> nat"
  assumes "countedEssences expression = 3"
  shows "countedEssences expression \<noteq> 1"
  using assms by simp

lemma a_rule_requiring_the_exact_words_of_scripture_would_exclude_the_one_essence_formula:
  fixes biblical formula :: "'kind"
    and literal asserted :: "'kind \<Rightarrow> bool"
  assumes "literal biblical \<and> \<not> literal formula"
    "\<forall> x. asserted x \<longrightarrow> literal x"
  shows "\<not> asserted formula"
  using requiring_explicit_scriptural_words_for_every_confession_would_exclude_an_uncited_formula[where fromFather=biblical and fromSon=formula and expressed=literal and confessed=asserted, OF assms] by blast

lemma substituting_nature_for_essence_preserves_a_claim_if_the_two_expressions_enter_it_only_by_reference:
  fixes father son :: "'person"
    and nature essence :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. nature p = essence p"
    "nature father = nature son"
  shows "essence father = essence son"
  using assms by metis

lemma an_unmodified_possessive_cannot_decide_the_acceptability_of_a_modified_genitive_without_a_grammar_rule:
  fixes bare modified :: "'kind"
    and licensed :: "'kind \<Rightarrow> bool"
  assumes "\<not> licensed bare"
    "licensed modified \<longrightarrow> licensed bare"
  shows "\<not> licensed modified"
  using assms by blast

lemma the_material_reading_of_from_one_essence_would_apply_to_of_one_essence_only_by_an_additional_transfer:
  fixes fromOne ofOne :: "'kind"
    and externalMaterial permissible :: "'kind \<Rightarrow> bool"
  assumes "externalMaterial fromOne"
    "externalMaterial fromOne \<longrightarrow> externalMaterial ofOne"
    "\<forall> x. externalMaterial x \<longrightarrow> \<not> permissible x"
  shows "\<not> permissible fromOne \<and> \<not> permissible ofOne"
  using assms by blast

lemma hilarys_three_cautions_supply_distinct_possible_misreadings_of_the_same_words:
  fixes names portion inheritance :: "'kind"
    and possible error :: "'kind \<Rightarrow> bool"
    and forbidden :: "bool"
  assumes "possible names \<and> possible portion \<and> possible inheritance"
    "error names \<and> error portion \<and> error inheritance"
    "(\<exists> r. possible r \<and> error r) \<longrightarrow> forbidden"
  shows "(possible portion \<and> error inheritance) \<and> forbidden"
  using assms by blast

lemma the_nicene_relation_of_son_to_father_needs_a_pneumatological_premise_to_yield_the_three_person_formula:
  fixes father son spirit :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
  assumes "essence son = essence father"
    "essence spirit = essence son"
  shows "(essence father = essence son \<and> essence father = essence spirit) \<and> (\<forall> n. essence father = n \<longrightarrow> essence son = n \<and> essence spirit = n)"
  using assms by metis

lemma a_two_person_consubstantiality_formula_alone_leaves_the_nature_of_a_third_subject_underdetermined:
  shows "(\<exists> n::nat. n = 0 \<and> n \<noteq> 1) \<and> \<not> (\<forall> f s t::nat. s = f \<longrightarrow> t = f)"
  by auto

lemma one_essence_of_three_and_three_persons_of_one_essence_can_record_the_same_distribution:
  fixes father son spirit :: "'person"
    and deity :: "'kind"
    and essence :: "'person \<Rightarrow> 'kind"
    and named :: "'person \<Rightarrow> bool"
  assumes "named father \<and> named son \<and> named spirit"
    "\<forall> p. named p \<longrightarrow> essence p = deity"
  shows "(essence father = essence son \<and> essence son = essence spirit) \<and> (\<exists> n. \<forall> p. named p \<longrightarrow> essence p = n)"
  using assms by metis

lemma hilarys_explanation_counts_hypostases_and_leaves_the_count_of_natures_unchanged:
  fixes persons hypostases substance :: "'kind"
    and subject nature :: "'person"
    and sense :: "'kind \<Rightarrow> 'person"
  assumes "sense hypostases = subject"
    "sense persons = sense hypostases"
    "sense substance = nature"
    "subject \<noteq> nature"
  shows "(sense hypostases = sense persons \<and> sense hypostases \<noteq> sense substance) \<and> persons \<noteq> substance"
  using the_synods_three_substances_can_express_distinct_subsistences_without_three_natures[where latinPersons=persons and greekHypostases=hypostases and latinSubstance=substance and subsistent=subject and nature=nature and sense=sense, OF assms] by metis

lemma the_neuter_one_and_the_plural_we_are_support_consubstantiality_without_losing_personal_distinction:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and accord :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son \<and> accord father son"
    "\<not> (\<exists> x. father = x \<and> son = x)"
  shows "(nature father = nature son \<and> father \<noteq> son) \<and> \<not> (\<forall> p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person[where father=father and son=son and nature=nature and inAccord=accord] assms unfolding unqualified_unity_def by blast

lemma two_heating_agents_exhibit_how_agreement_in_operation_can_fall_short_of_one_being:
  fixes first second :: "'kind"
    and heats :: "'kind \<Rightarrow> bool"
    and being :: "'kind \<Rightarrow> 'kind"
  assumes "heats first \<and> heats second"
    "being first \<noteq> being second"
  shows "(\<exists> a b. heats a \<and> heats b \<and> being a \<noteq> being b) \<and> \<not> (\<forall> a b. heats a \<longrightarrow> heats b \<longrightarrow> being a = being b)"
  using assms by blast

lemma a_modifier_can_license_the_genitive_of_description_which_the_bare_noun_lacks:
  fixes bare modified plural :: "'kind"
    and specifies licensed :: "'kind \<Rightarrow> bool"
  assumes "\<not> specifies bare \<and> specifies modified \<and> specifies plural"
    "\<forall> x. licensed x \<longleftrightarrow> specifies x"
  shows "(licensed modified \<and> licensed plural \<and> \<not> licensed bare) \<and> modified \<noteq> bare"
  using assms by metis

lemma the_genitive_of_form_admits_identity_where_an_expression_of_material_or_active_origin_requires_distinction:
  fixes subject :: "'kind"
    and form source :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "form subject subject"
    "\<forall> x. \<not> source x x"
  shows "\<not> source subject subject \<and> \<not> (\<forall> x y. form x y \<longrightarrow> source x y)"
  using assms by blast

lemma three_excluded_construals_of_consubstantiality_do_not_preclude_the_construal_by_natural_generation:
  fixes birth division merged external :: "'kind"
    and correct admissible :: "'kind \<Rightarrow> bool"
  assumes "correct birth"
    "\<not> correct division \<and> \<not> correct merged \<and> \<not> correct external"
    "\<forall> x. correct x \<longrightarrow> admissible x"
  shows "(admissible birth \<and> birth \<noteq> division \<and> birth \<noteq> merged \<and> birth \<noteq> external) \<and> \<not> (\<forall> x. \<not> admissible x)"
  using assms by metis

end
