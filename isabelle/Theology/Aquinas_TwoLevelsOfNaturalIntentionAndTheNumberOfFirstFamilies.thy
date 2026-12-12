theory Aquinas_TwoLevelsOfNaturalIntentionAndTheNumberOfFirstFamilies
  imports Aquinas_TheNewbornsFeedingAndTheMeasureOfBodilyDevelopment
begin

lemma an_outcome_outside_the_particular_agents_aim_does_not_thereby_fall_outside_what_is_intended_for_the_species:
  fixes female :: "'outcome"
    and particularAim needed priorProvision :: "'outcome \<Rightarrow> bool"
  assumes "\<not> particularAim female"
    "needed female"
    "\<forall> x. needed x \<longrightarrow> priorProvision x"
  shows "(priorProvision female \<and> \<not> particularAim female) \<and> \<not> (\<forall> x. priorProvision x \<longrightarrow> particularAim x)"
  using what_is_unintended_by_a_particular_generator_can_still_be_required_for_the_continuance_of_the_species[where outcome=female and particularAim=particularAim and needed=needed and priorProvision=priorProvision, OF assms] by blast

lemma excluding_weakness_and_an_unsuitable_material_excludes_an_outcome_only_if_those_two_explanations_are_exhaustive:
  fixes birth :: "'case"
    and weak unready female :: "'case \<Rightarrow> bool"
  assumes "\<not> weak birth \<and> \<not> unready birth"
    "female birth"
  shows "\<not> (\<forall> b. female b \<longrightarrow> (weak b \<or> unready b)) \<and> \<not> (\<forall> b. \<not> weak b \<longrightarrow> \<not> unready b \<longrightarrow> \<not> female b)"
  using assms by blast

lemma the_sufficiency_of_one_permanent_pair_does_not_exclude_the_fitness_of_other_pairs:
  fixes first descendants goal :: "nat"
  assumes "goal \<le> first"
    "0 < descendants"
  shows "goal \<le> first + descendants \<and> first < first + descendants"
  using assms by arith

lemma the_institution_named_by_genesis_yields_offspring_of_both_kinds_only_with_its_extension_to_natural_generation:
  fixes male female :: "'kind"
    and formed born :: "'kind \<Rightarrow> bool"
  assumes "formed male \<and> formed female"
    "\<forall> k. formed k \<longrightarrow> born k"
    "male \<noteq> female"
  shows "(born male \<and> born female) \<and> (\<exists> x y. born x \<and> born y \<and> x \<noteq> y)"
  using assms by blast

lemma the_completeness_of_human_nature_in_the_community_rules_out_an_exclusively_male_posterity:
  fixes male female :: "'kind"
    and belongs born :: "'kind \<Rightarrow> bool"
  assumes "belongs male \<and> belongs female"
    "\<forall> k. belongs k \<longrightarrow> born k"
    "female \<noteq> male"
  shows "(born male \<and> born female) \<and> \<not> (\<forall> k. born k \<longrightarrow> k = male)"
  using the_ambit_of_generation_includes_both_sexes[where male=male and female=female and belongsToHumanCompleteness=belongs and realized=born, OF assms(1,2)] assms(3) by blast

lemma the_two_predications_of_natural_intention_apply_different_standards_to_the_same_outcome:
  fixes localAim speciesAim :: "'respect"
    and female :: "'outcome"
    and intended :: "'respect \<Rightarrow> 'outcome \<Rightarrow> bool"
  assumes "\<not> intended localAim female"
    "intended speciesAim female"
  shows "localAim \<noteq> speciesAim \<and> \<not> (\<forall> r s x. intended r x \<longleftrightarrow> intended s x)"
  using assms by blast

lemma a_comparison_of_frequencies_between_two_winds_does_not_say_that_every_birth_under_either_wind_has_one_outcome:
  fixes north south total :: "nat"
  assumes "south < north"
    "north < total"
    "0 < south"
  shows "north < total \<and> 0 < south \<and> south < total \<and> \<not> (north = total \<and> south = 0)"
  using assms by arith

lemma the_hypothesis_of_bodily_obedience_supplies_a_distinct_possible_explanation_without_entailing_either_of_the_defects_in_the_objection:
  fixes possibleCase :: "'case"
    and bodilyObedience intended female weak unready :: "'case \<Rightarrow> bool"
  assumes "bodilyObedience possibleCase \<and> intended possibleCase"
    "\<forall> c. bodilyObedience c \<longrightarrow> intended c \<longrightarrow> female c"
    "\<not> weak possibleCase \<and> \<not> unready possibleCase"
  shows "(\<exists> c. female c \<and> \<not> weak c \<and> \<not> unready c) \<and> \<not> (\<forall> c. female c \<longrightarrow> (weak c \<or> unready c))"
  using excluding_weakness_and_an_unsuitable_material_excludes_an_outcome_only_if_those_two_explanations_are_exhaustive[where birth=possibleCase and weak=weak and unready=unready and female=female] assms by blast

lemma equal_numbers_follow_from_pairing_all_participants_once_while_the_mere_occurrence_of_both_groups_leaves_the_numbers_open:
  fixes pairs men women :: "nat"
  assumes "men = pairs"
    "women = pairs"
  shows "men = women \<and> (\<exists> m w :: nat. 0 < m \<and> 0 < w \<and> m \<noteq> w)"
  proof -
  have witness: "\<exists>m w :: nat. 0 < m \<and> 0 < w \<and> m \<noteq> w" by (intro exI[of _ 1] exI[of _ 2]) simp
  show ?thesis using assms witness by simp
qed

end
