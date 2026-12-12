theory Aquinas_TheTruthOfPredicationAndTheActThatGraspsIt
  imports Aquinas_LogicalConsequenceAndTheTimeOfDiscovery
begin

lemma requiring_the_combination_of_every_distinct_pair_of_conceptions_would_require_composition_even_across_separate_acts:
  fixes left right :: "'kind"
    and whenSeen :: "'kind \<Rightarrow> nat"
    and combines :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "whenSeen left < whenSeen right"
    "\<forall> x y. x \<noteq> y \<longrightarrow> combines x y"
  shows "combines left right \<and> \<not> (\<forall> x y. combines x y \<longrightarrow> whenSeen x = whenSeen y)"
  using assms by (metis less_irrefl)

lemma ordering_pairs_by_opposition_only_imposes_different_species_on_a_contradictory_pair_if_the_need_for_two_species_is_monotone_in_that_order:
  fixes natures contradictories :: "'kind"
    and distance :: "'kind \<Rightarrow> nat"
    and requiresTwo :: "'kind \<Rightarrow> bool"
  assumes "requiresTwo natures"
    "distance natures < distance contradictories"
    "\<forall> p q. distance p \<le> distance q \<longrightarrow> requiresTwo p \<longrightarrow> requiresTwo q"
  shows "requiresTwo contradictories \<and> natures \<noteq> contradictories"
  using assms by (metis less_imp_le less_irrefl)

lemma angelic_utterance_of_an_affirmation_and_a_negation_gives_evidence_of_both_contents_while_an_inference_to_two_intellectual_performances_needs_another_rule:
  fixes affirmative negative :: "'kind"
    and utters knows composes :: "'kind \<Rightarrow> bool"
  assumes "utters affirmative \<and> utters negative"
    "\<forall> p. utters p \<longrightarrow> knows p"
  shows "(knows affirmative \<and> knows negative) \<and> ((\<forall> p. utters p \<longrightarrow> composes p) \<longrightarrow> composes affirmative \<and> composes negative)"
  using assms by blast

lemma simple_apprehension_and_assembling_understood_terms_are_exclusive_descriptions_of_one_act_under_the_stated_division:
  fixes gaze :: "'kind"
    and simple divides combines :: "'kind \<Rightarrow> bool"
  assumes "simple gaze"
    "\<forall> a. simple a \<longrightarrow> \<not> divides a"
    "\<forall> a. combines a \<longrightarrow> divides a"
  shows "\<not> combines gaze \<and> \<not> (\<forall> a. simple a \<longrightarrow> combines a)"
  using assms by blast

lemma immediate_access_to_every_naturally_determined_predication_precludes_acquisition_by_later_composition_in_both_positive_and_negative_cases:
  fixes belongs excluded seenAtFirst needsJoining :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. belongs p \<longrightarrow> seenAtFirst p"
    "\<forall> p. excluded p \<longrightarrow> seenAtFirst p"
    "\<forall> p. needsJoining p \<longrightarrow> \<not> seenAtFirst p"
  shows "\<forall> p. belongs p \<or> excluded p \<longrightarrow> seenAtFirst p \<and> \<not> needsJoining p"
  using assms by blast

lemma the_complexity_of_what_is_understood_does_not_require_the_understanding_itself_to_be_composite:
  fixes thing :: "'person"
    and account :: "'kind"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and presents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and simple complexContent composedAct :: "'person \<Rightarrow> bool"
  assumes "sees thing account"
    "presents account thing"
    "\<forall> x f. sees x f \<longrightarrow> presents f x \<longrightarrow> simple x"
    "complexContent thing"
    "\<forall> x. simple x \<longrightarrow> \<not> composedAct x"
  shows "simple thing \<and> \<not> (\<forall> x. complexContent x \<longrightarrow> composedAct x)"
  using simple_intuition_of_complex_truths[where thing=thing and properAccount=account and seesEssence=sees and determinesComplex=presents and knownWithoutComposition=simple] assms by blast

lemma a_plurality_of_terms_suffices_for_an_attribution_only_when_a_predicative_link_is_also_present:
  fixes one other :: "'kind"
    and held :: "'kind \<Rightarrow> bool"
    and attributes removes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "held one \<and> held other"
    "one \<noteq> other"
    "\<not> attributes one other \<and> \<not> removes one other"
  shows "(\<exists> x y. held x \<and> held y \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. held x \<longrightarrow> held y \<longrightarrow> x \<noteq> y \<longrightarrow> attributes x y \<or> removes x y)"
  using assms by blast

lemma the_truth_of_an_affirmation_on_one_interpretation_determines_the_falsity_of_its_contradictory_on_that_same_interpretation:
  fixes statement alternative :: "bool"
  assumes "statement \<longleftrightarrow> alternative"
  shows "(\<not> statement \<longleftrightarrow> \<not> alternative) \<and> (statement \<longrightarrow> \<not> (\<not> alternative))"
  using assms by blast

lemma affirmative_and_negative_speech_can_manifest_knowledge_of_both_contents_without_manifesting_a_compositional_mode_of_knowing:
  fixes yes no :: "'kind"
    and utters knows simple builds :: "'kind \<Rightarrow> bool"
  assumes "utters yes \<and> utters no"
    "\<forall> p. utters p \<longrightarrow> knows p"
    "simple yes \<and> simple no"
    "\<forall> p. simple p \<longrightarrow> \<not> builds p"
  shows "(knows yes \<and> knows no) \<and> (\<not> builds yes \<and> \<not> builds no) \<and> \<not> (\<forall> p. utters p \<longrightarrow> builds p)"
  using angelic_utterance_of_an_affirmation_and_a_negation_gives_evidence_of_both_contents_while_an_inference_to_two_intellectual_performances_needs_another_rule[where affirmative=yes and negative=no and utters=utters and knows=knows and composes=builds] assms by blast

end
