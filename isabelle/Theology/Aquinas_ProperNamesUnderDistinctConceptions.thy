theory Aquinas_ProperNamesUnderDistinctConceptions
  imports Aquinas_AffirmationNegationAndTheDivineSubstance
begin

lemma the_stone_and_lion_examples_do_not_make_every_borrowed_name_metaphorical_without_a_universal_rule:
  fixes stone lion goodness :: "'kind"
    and fromCreatures metaphorical :: "'kind \<Rightarrow> bool"
  assumes "(fromCreatures stone \<and> metaphorical stone) \<and> (fromCreatures lion \<and> metaphorical lion)"
    "fromCreatures goodness"
    "\<forall> k. fromCreatures k \<longrightarrow> metaphorical k"
  shows "metaphorical stone \<and> metaphorical lion \<and> metaphorical goodness"
  using assms by auto

lemma the_dionysian_negation_would_exclude_proper_predication_if_it_concerned_the_entire_perfection:
  fixes wisdom :: "'kind"
    and betterDenied proper :: "'kind \<Rightarrow> bool"
  assumes "betterDenied wisdom"
    "\<forall> k. betterDenied k \<longrightarrow> \<not> proper k"
  shows "\<not> proper wisdom"
  using assms by auto

lemma created_grammar_implies_universal_metaphor_only_if_it_enters_every_names_meaning:
  fixes word :: "'kind"
    and bodilyGrammar bodilyContent proper :: "'kind \<Rightarrow> bool"
  assumes "bodilyGrammar word"
    "\<forall> k. bodilyGrammar k \<longrightarrow> bodilyContent k"
    "\<forall> k. bodilyContent k \<longrightarrow> \<not> proper k"
  shows "\<not> proper word"
  using assms by auto

lemma the_received_ambrosian_division_provides_a_counterexample_to_universal_metaphor:
  fixes wisdom brightness :: "'kind"
    and divineTitle expressesMajesty transferred :: "'kind \<Rightarrow> bool"
  assumes "(divineTitle wisdom \<and> expressesMajesty wisdom) \<and> (divineTitle brightness \<and> transferred brightness)"
    "\<forall> n. expressesMajesty n \<longrightarrow> \<not> transferred n"
  shows "(\<exists> n. divineTitle n \<and> transferred n) \<and> \<not> (\<forall> n. divineTitle n \<longrightarrow> transferred n)"
  using assms by auto

lemma the_likeness_and_unity_titles_in_ambroses_argument_both_bear_on_the_sons_divinity:
  fixes mirror wisdom :: "'kind"
    and indicatesLikeness indicatesUnity supportsDivineConfession :: "'kind \<Rightarrow> bool"
  assumes "indicatesLikeness mirror \<and> indicatesUnity wisdom"
    "\<forall> n. indicatesLikeness n \<longrightarrow> supportsDivineConfession n"
    "\<forall> n. indicatesUnity n \<longrightarrow> supportsDivineConfession n"
  shows "supportsDivineConfession mirror \<and> supportsDivineConfession wisdom"
  using assms by auto

lemma affirming_a_perfection_and_removing_its_created_manner_give_two_distinct_predications:
  fixes god :: "'person"
    and life :: "'kind"
    and pure fromCreature :: "'kind \<Rightarrow> bool"
    and thingFits mannerFits :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "pure life"
    "\<forall> n. pure n \<longrightarrow> thingFits n god"
    "\<forall> n. pure n \<longrightarrow> fromCreature n"
    "\<forall> n. fromCreature n \<longrightarrow> \<not> mannerFits n god"
  shows "thingFits life god \<and> \<not> (\<forall> n. thingFits n god \<longrightarrow> mannerFits n god)"
  using perfection_and_mode_of_signifying[where god=god and simpleName=pure and fromCreature=fromCreature and thingFits=thingFits and modeFits=mannerFits, OF assms(2,3,4), rule_format, where n=life] assms(1) by blast

lemma only_some_names_include_the_specific_way_a_creature_participates_in_the_perfection:
  fixes stone life :: "'kind"
    and includesMatter pureContent proper :: "'kind \<Rightarrow> bool"
  assumes "includesMatter stone \<and> pureContent life"
    "\<forall> k. includesMatter k \<longrightarrow> \<not> proper k"
    "\<forall> k. pureContent k \<longrightarrow> proper k"
  shows "\<not> proper stone \<and> proper life"
  using assms by auto

lemma a_transcendent_mode_can_warrant_denying_a_created_measure_while_affirming_its_perfection:
  fixes life :: "'kind"
    and eminent finiteMode trulyPredicated :: "'kind \<Rightarrow> bool"
  assumes "eminent life"
    "\<forall> k. eminent k \<longrightarrow> \<not> finiteMode k"
    "\<forall> k. eminent k \<longrightarrow> trulyPredicated k"
  shows "\<not> finiteMode life \<and> trulyPredicated life"
  using assms by auto

lemma a_corporeal_condition_can_belong_to_the_word_form_without_belonging_to_what_the_word_means:
  fixes goodness :: "'kind"
    and corporealMode corporealContent :: "'kind \<Rightarrow> bool"
  assumes "corporealMode goodness"
    "\<not> corporealContent goodness"
  shows "\<not> (\<forall> k. corporealMode k \<longrightarrow> corporealContent k)"
  using assms by auto

lemma equating_the_divine_referents_yields_synonymy_only_under_a_reference_only_criterion:
  fixes wisdom goodness :: "'kind"
    and god :: "'person"
    and reference :: "'kind \<Rightarrow> 'person"
    and synonymous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reference wisdom = god \<and> reference goodness = god"
    "\<forall> x y. reference x = reference y \<longrightarrow> synonymous x y"
  shows "synonymous wisdom goodness"
  using assms(1) assms(2)[rule_format, where x=wisdom and y=goodness] by simp

lemma the_vanity_objection_needs_different_grounded_concepts_to_have_different_real_subjects:
  fixes first second :: "'kind"
    and referent :: "'kind \<Rightarrow> 'person"
    and grounded :: "'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "referent first = referent second"
    "\<forall> x y. grounded x \<longrightarrow> grounded y \<longrightarrow> referent x = referent y \<longrightarrow> x = y"
  shows "\<not> (grounded first \<and> grounded second)"
  using assms(1,2) assms(3)[rule_format, where x=first and y=second] by blast

lemma the_objection_transfers_the_order_of_unity_in_reality_to_every_conception_of_that_reality:
  fixes maximallyOne severalConcepts weakerUnity oneMeaning synonyms :: "bool"
  assumes "severalConcepts \<longrightarrow> weakerUnity"
    "maximallyOne"
    "maximallyOne \<longrightarrow> \<not> weakerUnity"
    "\<not> severalConcepts \<longrightarrow> oneMeaning"
    "oneMeaning \<longrightarrow> synonyms"
  shows "synonyms"
  using assms by auto

lemma jeremiahs_sequence_is_a_counterexample_to_the_claim_that_all_divine_titles_repeat_a_single_meaning:
  fixes mighty great :: "'kind"
    and divineTitle :: "'kind \<Rightarrow> bool"
    and synonyms redundant :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "divineTitle mighty \<and> divineTitle great"
    "\<not> redundant mighty great"
    "\<forall> x y. synonyms x y \<longrightarrow> redundant x y"
  shows "\<not> (\<forall> x y. divineTitle x \<longrightarrow> divineTitle y \<longrightarrow> synonyms x y)"
  using assms by auto

lemma one_simple_cause_can_ground_two_non_synonymous_names_through_distinct_created_perfections:
  fixes wise good wisdom goodness :: "'kind"
    and god :: "'person"
    and referent :: "'kind \<Rightarrow> 'person"
    and sense :: "'kind \<Rightarrow> 'kind"
    and synonymous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "referent wise = god \<and> referent good = god"
    "sense wise = wisdom \<and> sense good = goodness"
    "wisdom \<noteq> goodness"
    "\<forall> n m. synonymous n m \<longrightarrow> sense n = sense m"
  shows "referent wise = referent good \<and> \<not> synonymous wise good"
  using one_referent_diverse_conceptions[where god=god and a=wise and b=good and referent=referent and sense=sense and synonymous=synonymous] assms by blast

lemma the_concept_between_name_and_thing_explains_why_equal_reference_is_insufficient_for_synonymy:
  fixes first second :: "'kind"
    and conceptOf :: "'kind \<Rightarrow> 'kind"
    and synonyms :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "conceptOf first \<noteq> conceptOf second"
    "\<forall> x y. synonyms x y \<longrightarrow> conceptOf x = conceptOf y"
  shows "\<not> synonyms first second"
  using assms(1) assms(2)[rule_format, where x=first and y=second] by blast

lemma several_concepts_can_each_have_a_ground_in_one_simple_reality:
  fixes first second :: "'kind"
    and god :: "'person"
    and represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and grounded :: "'kind \<Rightarrow> bool"
  assumes "represents first god \<and> represents second god"
    "\<forall> n p. represents n p \<longrightarrow> grounded n"
  shows "(\<exists> p. represents first p \<and> represents second p) \<and> grounded first \<and> grounded second"
  using assms by auto

lemma many_created_representations_are_consistent_with_the_unity_of_their_cause:
  fixes first second :: "'kind"
    and god :: "'person"
    and issuedFrom :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "issuedFrom first god \<and> issuedFrom second god"
  shows "(\<exists> p. issuedFrom first p \<and> issuedFrom second p) \<and> \<not> (\<forall> x y p. issuedFrom x p \<longrightarrow> issuedFrom y p \<longrightarrow> x = y)"
  using assms by auto

end
