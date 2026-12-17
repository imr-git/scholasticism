theory Aquinas_WhatAProbeRevealsAndToWhom
  imports Aquinas_TheAssailantsPurposeAndTheJusticeOfPermission
begin

lemma abrahams_trial_refutes_an_exclusive_agent_claim_only_if_testing_is_taken_in_its_common_sense:
  fixes god devil :: "'agent"
    and tests aimsAtSin :: "'agent \<Rightarrow> bool"
  assumes "tests god"
    "god \<noteq> devil"
    "\<not> aimsAtSin god"
  shows "(\<exists> a. tests a \<and> a \<noteq> devil \<and> \<not> aimsAtSin a) \<and> \<not> (\<forall> a. tests a \<longrightarrow> a = devil)"
  using assms by blast

lemma knowing_every_observed_act_leaves_the_test_of_an_unobserved_disposition_open:
  fixes outward inward :: "'fact"
    and observable known :: "'fact \<Rightarrow> bool"
  assumes "observable outward"
    "\<forall> f. observable f \<longrightarrow> known f"
    "\<not> known inward"
  shows "(known outward \<and> \<not> observable inward \<and> outward \<noteq> inward) \<and> \<not> (\<forall> f. known f)"
  using assms by metis

lemma a_path_to_a_voluntary_fault_can_be_opened_without_the_power_to_complete_the_fault_by_compulsion:
  fixes proposal :: "'episode"
    and suggested compelled consents :: "'episode \<Rightarrow> bool"
  assumes "suggested proposal"
    "\<not> consents proposal"
    "\<forall> e. compelled e \<longrightarrow> consents e"
  shows "(suggested proposal \<and> \<not> compelled proposal) \<and> \<not> (\<forall> e. suggested e \<longrightarrow> consents e)"
  using assms by blast

lemma pauls_sending_someone_to_learn_and_the_tempters_attempt_to_deceive_have_different_ulterior_ends_with_regard_to_the_same_people:
  fixes paul tempter :: "'agent"
    and seeksNews deceives :: "'agent \<Rightarrow> bool"
  assumes "seeksNews paul \<and> \<not> deceives paul"
    "deceives tempter"
  shows "(seeksNews paul \<and> paul \<noteq> tempter) \<and> \<not> (\<forall> a. seeksNews a \<longrightarrow> deceives a)"
  using assms by metis

lemma two_tests_can_seek_knowledge_of_a_person_while_aiming_respectively_at_promotion_or_ruin:
  fixes examination entrapment :: "'test"
    and knowledge promotion ruin :: "'end"
    and immediate ulterior :: "'test \<Rightarrow> 'end"
  assumes "immediate examination = knowledge \<and> immediate entrapment = knowledge"
    "ulterior examination = promotion \<and> ulterior entrapment = ruin"
    "promotion \<noteq> ruin"
  shows "(immediate examination = immediate entrapment \<and> ulterior examination \<noteq> ulterior entrapment) \<and> \<not> (\<forall> x y. immediate x = immediate y \<longrightarrow> ulterior x = ulterior y)"
  using assms by metis

lemma gods_trial_can_make_love_known_to_the_person_tested_without_any_acquisition_of_knowledge_by_god:
  fixes god witness :: "'agent"
    and fidelity :: "'fact"
    and knew learns :: "'agent \<Rightarrow> 'fact \<Rightarrow> bool"
    and reveals :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'fact \<Rightarrow> bool"
  assumes "knew god fidelity"
    "reveals god witness fidelity"
    "\<forall> x y f. reveals x y f \<longrightarrow> learns y f"
    "\<forall> x f. knew x f \<longrightarrow> \<not> learns x f"
  shows "(learns witness fidelity \<and> \<not> learns god fidelity \<and> knew god fidelity) \<and> witness \<noteq> god"
  using a_test_can_disclose_fidelity_to_others_without_new_divine_knowledge[where god=god and witness=witness and fidelity=fidelity and alreadyKnows=knew and learns=learns and revealsTo=reveals, OF assms] assms(1) by metis

lemma the_material_on_which_a_disposition_is_tested_need_not_have_the_experimental_intention_of_the_one_using_it:
  fixes agent occasion :: "'item"
    and uses :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and discloses intends :: "'item \<Rightarrow> bool"
  assumes "uses agent occasion \<and> intends agent"
    "discloses occasion \<and> \<not> intends occasion"
  shows "(uses agent occasion \<and> discloses occasion \<and> agent \<noteq> occasion) \<and> \<not> (\<forall> x. discloses x \<longrightarrow> intends x)"
  using assms by metis

lemma the_proper_office_of_harmful_testing_and_the_attribution_of_a_test_to_god_have_different_conditions:
  fixes abraham seduction :: "'test"
    and manifests aimsAtFall hostileOffice :: "'test \<Rightarrow> bool"
  assumes "manifests abraham \<and> manifests seduction"
    "\<not> aimsAtFall abraham \<and> aimsAtFall seduction"
    "\<forall> e. hostileOffice e \<longleftrightarrow> aimsAtFall e"
  shows "(manifests abraham \<and> \<not> hostileOffice abraham) \<and> (manifests seduction \<and> hostileOffice seduction) \<and> abraham \<noteq> seduction"
  using assms by metis

lemma a_response_to_a_probe_can_separate_interior_dispositions_that_the_same_prior_outward_conduct_left_undetermined:
  fixes first second :: "'person"
    and before answer disposition :: "'person \<Rightarrow> 'kind"
    and interpretationOf :: "'kind \<Rightarrow> 'kind"
  assumes "before first = before second"
    "disposition first \<noteq> disposition second"
    "interpretationOf (answer first) = disposition first \<and> interpretationOf (answer second) = disposition second"
  shows "answer first \<noteq> answer second \<and> \<not> (\<exists>decode. decode (before first) = disposition first \<and> decode (before second) = disposition second) \<and> first \<noteq> second"
  using knowledge_of_a_disposition_from_a_sign_can_increase_when_a_subtler_observer_distinguishes_states_the_coarser_sign_does_not[where first=first and second=second and coarse=before and fine=answer and state=disposition and readFine=interpretationOf, OF assms] assms(2) by metis

lemma an_induced_stirring_of_the_lower_powers_is_compatible_with_a_refusal_of_the_resulting_inclination:
  fixes trial :: "'episode"
    and proposed stirred resists obeys :: "'episode \<Rightarrow> bool"
  assumes "proposed trial"
    "\<forall> e. proposed e \<longrightarrow> stirred e"
    "resists trial"
    "\<forall> e. resists e \<longrightarrow> \<not> obeys e"
  shows "(proposed trial \<and> stirred trial \<and> \<not> obeys trial) \<and> \<not> (\<forall> e. proposed e \<longrightarrow> obeys e)"
  using a_stirred_passion_can_be_resisted_by_the_human_will[where impulse=trial and stirred=stirred and resists=resists and obeys=obeys] assms by blast

end
