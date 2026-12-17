theory Aquinas_NamingThroughSignsAndPerfections
  imports Aquinas_TheAssentOfFaithAndRevealedSigns
begin

lemma the_dionysian_denial_requires_all_reference_to_be_adequate_to_the_divine_essence:
  fixes names adequatelyNames :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. \<not> adequatelyNames n"
    "\<forall> n. names n \<longrightarrow> adequatelyNames n"
  shows "\<not> (\<exists> n. names n)"
  using assms by auto

lemma the_abstract_concrete_dilemma_excludes_all_names_only_with_two_semantic_bridges:
  fixes names concrete abstractName :: "'kind \<Rightarrow> bool"
    and composite incomplete :: "bool"
  assumes "\<forall> k. names k \<longrightarrow> concrete k \<or> abstractName k"
    "\<forall> k. names k \<longrightarrow> concrete k \<longrightarrow> composite"
    "\<forall> k. names k \<longrightarrow> abstractName k \<longrightarrow> incomplete"
    "\<not> composite \<and> \<not> incomplete"
  shows "\<not> (\<exists> k. names k)"
  using assms by auto

lemma the_grammatical_objection_uses_an_exhaustive_division_and_reads_each_form_as_a_real_condition:
  fixes noun verb demonstrative relative quality temporal sensible antecedent names :: "bool"
  assumes "names \<longrightarrow> noun \<or> verb \<or> demonstrative \<or> relative"
    "noun \<longrightarrow> quality"
    "verb \<longrightarrow> temporal"
    "demonstrative \<longrightarrow> sensible"
    "relative \<longrightarrow> antecedent"
    "antecedent \<longrightarrow> noun \<or> verb \<or> demonstrative"
    "\<not> quality \<and> \<not> temporal \<and> \<not> sensible"
  shows "\<not> names"
  using assms by auto

lemma either_biblical_wording_of_exodus_fifteen_supplies_a_name_for_the_divine_subject:
  fixes mighty divineName :: "'kind"
    and god :: "'person"
    and namedInLatin namedInHebrew refers :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "namedInLatin mighty god"
    "namedInHebrew divineName god"
    "\<forall> n p. namedInLatin n p \<longrightarrow> refers n p"
    "\<forall> n p. namedInHebrew n p \<longrightarrow> refers n p"
  shows "refers mighty god \<and> refers divineName god \<and> (\<exists> n. refers n god)"
  using assms by auto

lemma a_created_effect_can_supply_a_concept_and_then_a_word_referring_to_a_cause_it_does_not_define:
  fixes effect concept word god :: "'kind"
    and knownEffect :: "'kind \<Rightarrow> bool"
    and derivedFrom expresses refers definesNature :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knownEffect effect \<and> derivedFrom concept effect"
    "\<forall> c e. knownEffect e \<longrightarrow> derivedFrom c e \<longrightarrow> refers c god"
    "expresses word concept"
    "\<forall> n c. expresses n c \<longrightarrow> refers c god \<longrightarrow> refers n god"
    "\<not> definesNature word god"
  shows "refers word god \<and> \<not> definesNature word god"
  using assms by auto

lemma a_name_can_reach_what_exceeds_its_concepts_adequacy:
  fixes god :: "'person"
    and conceptOf :: "'kind \<Rightarrow> 'kind"
    and refers comprehends :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and ourName :: "'kind \<Rightarrow> bool"
  assumes "\<exists> n. ourName n \<and> refers (conceptOf n) god"
    "\<forall> n. ourName n \<longrightarrow> \<not> comprehends (conceptOf n) god"
  shows "\<not> (\<forall> n. ourName n \<longrightarrow> refers (conceptOf n) god \<longrightarrow> comprehends (conceptOf n) god)"
  using a_name_reaches_its_object_through_a_concept[where god=god and sign=conceptOf and refers=refers and comprehends=comprehends and ourName=ourName, OF assms] by blast

lemma the_abstract_and_the_concrete_can_mark_different_features_of_one_referent:
  fixes abstractName concreteName :: "'kind"
    and god :: "'person"
    and denotes :: "'kind \<Rightarrow> 'person"
    and marksForm marksSubsistent :: "'kind \<Rightarrow> bool"
  assumes "marksForm abstractName \<and> marksSubsistent concreteName"
    "denotes abstractName = god \<and> denotes concreteName = god"
  shows "denotes abstractName = denotes concreteName \<and> marksForm abstractName \<and> marksSubsistent concreteName"
  using assms by auto

lemma terms_with_temporal_grammar_can_refer_to_one_unchanging_divine_subject:
  fixes past future :: "'kind"
    and included :: "'kind \<Rightarrow> bool"
    and state :: "'kind \<Rightarrow> nat"
  assumes "included past \<and> included future"
    "past \<noteq> future"
    "state past = state future"
  shows "\<not> (\<forall> x y. included x \<longrightarrow> included y \<longrightarrow> x \<noteq> y \<longrightarrow> state x \<noteq> state y)"
  using distinct_tenses_can_refer_to_different_times_included_in_one_unchanged_eternity[OF assms] by blast

lemma intellectual_demonstration_can_supply_the_antecedent_of_a_relative_pronoun:
  fixes god :: "'kind"
    and understood sensible pointedTo referable :: "'kind \<Rightarrow> bool"
  assumes "understood god \<and> \<not> sensible god"
    "\<forall> k. understood k \<longrightarrow> pointedTo k"
    "\<forall> k. pointedTo k \<longrightarrow> referable k"
  shows "referable god \<and> \<not> sensible god"
  using assms by auto

end
