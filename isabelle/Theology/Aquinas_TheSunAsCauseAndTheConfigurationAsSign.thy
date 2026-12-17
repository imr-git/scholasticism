theory Aquinas_TheSunAsCauseAndTheConfigurationAsSign
  imports Aquinas_WhyAquinasCallsNaturalPowersSeminalReasons
begin

lemma indicating_changes_in_the_weather_and_producing_them_are_distinct_relations_in_the_damascenes_statement:
  fixes rain :: "'event"
    and indicated independentlyCaused :: "'event \<Rightarrow> bool"
  assumes "indicated rain"
    "\<not> independentlyCaused rain"
  shows "(\<exists> x. indicated x \<and> \<not> independentlyCaused x) \<and> \<not> (\<forall> x. indicated x \<longrightarrow> independentlyCaused x)"
  using assms by blast

lemma a_local_agent_and_patient_establish_sufficiency_in_their_own_order_only_if_no_further_active_condition_is_needed:
  fixes caseOne :: "'occasion"
    and agent patient further occurs :: "'occasion \<Rightarrow> bool"
  assumes "agent caseOne \<and> patient caseOne"
    "\<not> further caseOne"
    "\<forall> e. occurs e \<longrightarrow> further e"
  shows "(agent caseOne \<and> patient caseOne \<and> \<not> occurs caseOne) \<and> \<not> (\<forall> e. agent e \<longrightarrow> patient e \<longrightarrow> occurs e)"
  using assms by blast

lemma the_inference_from_an_unshared_elemental_quality_needs_the_claim_that_all_causal_likeness_is_likeness_in_species:
  fixes body :: "'cause"
    and warmth :: "'effect"
    and produces hasAsQuality :: "'cause \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "\<not> hasAsQuality body warmth"
    "\<forall> c e. produces c e \<longrightarrow> hasAsQuality c e"
  shows "\<not> produces body warmth"
  using assms by blast

lemma two_twins_of_different_sexes_under_one_assigned_configuration_refute_a_single_valued_inference_from_that_configuration:
  fixes elder younger :: "'twin"
    and sign :: "'twin \<Rightarrow> 'sign"
    and outcome :: "'twin \<Rightarrow> 'outcome"
  assumes "sign elder = sign younger"
    "outcome elder \<noteq> outcome younger"
  shows "elder \<noteq> younger \<and> \<not> (\<exists>predict. predict (sign elder) = outcome elder \<and> predict (sign younger) = outcome younger)"
  using assms by metis

lemma a_single_contribution_of_sunlight_to_the_life_of_a_plant_proves_a_celestial_contribution_without_proving_universal_causality:
  fixes sun :: "'body"
    and growth :: "'event"
    and above :: "'body \<Rightarrow> bool"
    and contributes :: "'body \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "above sun"
    "contributes sun growth"
  shows "(\<exists> s e. above s \<and> contributes s e) \<and> \<not> (\<forall> s e. above s \<longrightarrow> \<not> contributes s e)"
  using assms by blast

lemma tracing_diverse_changes_to_uniform_celestial_motion_requires_both_the_historical_ranking_and_the_causal_principle:
  fixes heaven element :: "'body"
    and lessVariable source :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
    and onlyLocal varied :: "'body \<Rightarrow> bool"
  assumes "onlyLocal heaven"
    "varied element"
    "\<forall> x y. onlyLocal x \<longrightarrow> varied y \<longrightarrow> lessVariable x y"
    "\<forall> x y. lessVariable x y \<longrightarrow> source x y"
  shows "lessVariable heaven element \<and> source heaven element"
  using the_celestial_causal_order_depends_on_a_historical_physical_premise[where heaven=heaven and elemental=element and lessChangeable=lessVariable and sourceOfMotion=source and movesOnlyLocally=onlyLocal and variedChanges=varied, OF assms] assms(1-3) by blast

lemma denying_that_the_stars_are_first_causes_of_generation_leaves_open_their_subordinate_bodily_influence:
  fixes sun :: "'cause"
    and first bodilyCause divine :: "'cause \<Rightarrow> bool"
  assumes "bodilyCause sun \<and> \<not> first sun"
    "\<forall> x. divine x \<longrightarrow> first x"
  shows "(bodilyCause sun \<and> \<not> divine sun) \<and> \<not> (\<forall> x. bodilyCause x \<longrightarrow> first x)"
  using assms by blast

lemma an_unchanging_separate_pattern_alone_cannot_explain_temporal_variation_under_a_rule_making_it_the_sufficient_determiner:
  fixes first second :: "'season"
    and ideal :: "'season \<Rightarrow> 'pattern"
    and grows :: "'season \<Rightarrow> bool"
  assumes "ideal first = ideal second"
    "grows first \<and> \<not> grows second"
  shows "first \<noteq> second \<and> \<not> (\<forall> a b. ideal a = ideal b \<longrightarrow> grows a \<longrightarrow> grows b)"
  using assms by metis

lemma having_the_power_to_produce_a_kind_of_effect_does_not_require_membership_in_the_species_of_the_effect:
  fixes cause effect :: "'being"
    and speciesOf :: "'being \<Rightarrow> 'species"
    and produces likeInPower :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "produces cause effect"
    "\<forall> x y. produces x y \<longrightarrow> likeInPower x y"
    "speciesOf cause \<noteq> speciesOf effect"
  shows "(likeInPower cause effect \<and> cause \<noteq> effect) \<and> \<not> (\<forall> x y. likeInPower x y \<longrightarrow> speciesOf x = speciesOf y)"
  using assms by metis

lemma the_same_input_can_yield_different_results_when_the_result_also_depends_on_the_disposition_of_the_recipient:
  fixes first second :: "'twin"
    and sky :: "'twin \<Rightarrow> 'sky"
    and disposition :: "'twin \<Rightarrow> 'material"
    and outcome :: "'twin \<Rightarrow> 'result"
    and resultFrom :: "'sky \<Rightarrow> 'material \<Rightarrow> 'result"
  assumes "sky first = sky second"
    "outcome first \<noteq> outcome second"
    "\<forall> x. outcome x = resultFrom (sky x) (disposition x)"
  shows "disposition first \<noteq> disposition second \<and> \<not> (\<forall> x y. sky x = sky y \<longrightarrow> outcome x = outcome y)"
  using assms by metis

end
