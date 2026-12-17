theory Given_Testimony_And_The_Conditions_Of_Swearing_Disputed
  imports Dispensation_Commutation_And_The_Office_Of_The_Steward_Disputed Oaths_And_Testimony
begin

lemma quoting_scripture_tests_an_overbroad_definition_of_an_oath_as_any_use_of_divine_testimony:
  fixes usesDivineTestimony swears :: "'a \<Rightarrow> bool"
    and quotation :: "'a"
  assumes "usesDivineTestimony quotation"
    "\<not> swears quotation"
  shows "\<not> (\<forall> a. usesDivineTestimony a \<longleftrightarrow> swears a)"
  using assms by blast

lemma the_objection_from_rendering_an_oath_requires_calling_a_witness_to_exclude_every_form_of_rendering:
  fixes rendersToGod merelyCallsAWitness :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "rendersToGod oath"
    "\<forall> a. merelyCallsAWitness a \<longrightarrow> \<not> rendersToGod a"
  shows "\<not> merelyCallsAWitness oath"
  using assms by blast

lemma distinct_offices_do_not_require_distinct_officeholders_at_every_invocation:
  fixes judge witness :: "'p \<Rightarrow> bool"
    and invoked :: "'p"
  assumes "judge invoked"
    "witness invoked"
  shows "\<not> (\<forall> p. judge p \<longrightarrow> \<not> witness p)"
  using assms by blast

lemma augustines_interpretation_treats_an_oath_by_god_as_a_formula_calling_god_to_witness:
  fixes formulaByGod callsGodWitness spellsWitness :: "'s \<Rightarrow> bool"
    and utterance :: "'s"
  assumes "formulaByGod utterance"
    "\<forall> s. formulaByGod s \<longrightarrow> callsGodWitness s"
    "\<not> spellsWitness utterance"
  shows "\<exists> s. callsGodWitness s \<and> \<not> spellsWitness s"
  using assms by blast

lemma an_authority_already_given_can_be_used_without_requesting_a_new_testimony:
  fixes usesGivenTestimony requestsTestimony swears :: "'a \<Rightarrow> bool"
    and citation :: "'a"
  assumes "usesGivenTestimony citation"
    "\<not> requestsTestimony citation"
    "\<forall> a. swears a \<longrightarrow> requestsTestimony a"
  shows "usesGivenTestimony citation \<and> \<not> swears citation"
  using assms by blast

lemma rendering_an_oath_can_refer_to_performance_or_to_the_acknowledgment_in_invoking_god:
  fixes performsUndertaking invokesInfallibleWitness acknowledgesTruth rendersToGod :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "performsUndertaking act \<or> invokesInfallibleWitness act"
    "\<forall> a. performsUndertaking a \<longrightarrow> rendersToGod a"
    "\<forall> a. invokesInfallibleWitness a \<longrightarrow> acknowledgesTruth a"
    "\<forall> a. acknowledgesTruth a \<longrightarrow> rendersToGod a"
  shows "rendersToGod act"
  using assms by blast

lemma manifesting_the_truth_by_judgment_explains_how_god_can_be_named_under_both_offices:
  fixes exercisesJudgment makesTruthManifest givesWitness :: "'a \<Rightarrow> bool"
    and instanceOfJudgment :: "'a"
  assumes "exercisesJudgment instanceOfJudgment"
    "makesTruthManifest instanceOfJudgment"
    "\<forall> a. makesTruthManifest a \<longrightarrow> givesWitness a"
  shows "\<exists> a. exercisesJudgment a \<and> givesWitness a"
  using assms by blast

lemma an_unrestricted_reading_of_the_prohibition_in_matthew_and_james_excludes_every_lawful_oath:
  fixes oath forbidden lawful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. oath a \<longrightarrow> forbidden a"
    "\<forall> a. forbidden a \<longrightarrow> \<not> lawful a"
  shows "\<not> (\<exists> a. oath a \<and> lawful a)"
  using assms by blast

lemma the_bad_tree_analogy_requires_the_bad_origin_to_be_attributable_to_the_very_act_being_judged:
  fixes occasionedByEvil wrong lawful :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "occasionedByEvil oath"
    "\<forall> a. occasionedByEvil a \<longrightarrow> wrong a"
    "\<forall> a. wrong a \<longrightarrow> \<not> lawful a"
  shows "\<not> lawful oath"
  using assms by blast

lemma the_objection_from_testing_god_equates_an_appeal_to_testimony_with_a_demand_for_a_sign:
  fixes seeksTestimony demandsTest testsGod :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "seeksTestimony oath"
    "\<forall> a. seeksTestimony a \<longrightarrow> demandsTest a"
    "\<forall> a. demandsTest a \<longrightarrow> testsGod a"
  shows "testsGod oath"
  using assms by blast

lemma deuteronomys_positive_injunction_precludes_the_unqualified_prohibition_of_every_oath:
  fixes oath positivelyEnjoined forbidden :: "'a \<Rightarrow> bool"
    and namedInvocation :: "'a"
  assumes "oath namedInvocation"
    "positivelyEnjoined namedInvocation"
    "\<forall> a. positivelyEnjoined a \<longrightarrow> \<not> forbidden a"
  shows "\<not> (\<forall> a. oath a \<longrightarrow> forbidden a)"
  using assms by blast

lemma apostolic_written_oaths_test_the_reading_that_christs_words_prohibit_every_instance:
  fixes writtenOath justifiedOath prohibited :: "'a \<Rightarrow> bool"
    and letter :: "'a"
  assumes "writtenOath letter"
    "justifiedOath letter"
    "\<forall> a. justifiedOath a \<longrightarrow> \<not> prohibited a"
  shows "\<not> (\<forall> a. writtenOath a \<longrightarrow> prohibited a)"
  using assms by blast

lemma a_hearers_weakness_can_occasion_an_oath_without_becoming_a_fault_of_its_speaker:
  fixes occasionedByHearerWeakness speakerUsesWell speakerAtFault :: "'a \<Rightarrow> bool"
    and persuaded :: "'a"
  assumes "occasionedByHearerWeakness persuaded"
    "speakerUsesWell persuaded"
    "\<forall> a. speakerUsesWell a \<longrightarrow> \<not> speakerAtFault a"
  shows "\<not> (\<forall> a. occasionedByHearerWeakness a \<longrightarrow> speakerAtFault a)"
  using assms by blast

lemma an_oath_can_appeal_to_future_disclosure_without_demanding_a_sign_now:
  fixes awaitsDisclosure requiresPresentSign :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "awaitsDisclosure oath"
    "\<not> requiresPresentSign oath"
  shows "\<not> (\<forall> a. awaitsDisclosure a \<longrightarrow> requiresPresentSign a)"
  using assms by blast

lemma the_objection_of_redundancy_requires_the_terms_to_name_the_same_relevant_requirement:
  fixes trueSpeech justUndertaking :: "'a \<Rightarrow> bool"
    and unjustPromise :: "'a"
  assumes "trueSpeech unjustPromise"
    "\<not> justUndertaking unjustPromise"
  shows "\<not> (\<forall> a. trueSpeech a \<longleftrightarrow> justUndertaking a)"
  using assms by blast

lemma the_objection_from_devotion_and_faith_requires_some_swearer_who_meets_the_list_and_still_lacks_a_requisite:
  fixes listedConditions hasFaith goodUse :: "'a \<Rightarrow> bool"
    and instanceOfOath :: "'a"
  assumes "listedConditions instanceOfOath"
    "\<not> hasFaith instanceOfOath"
    "\<forall> a. goodUse a \<longrightarrow> hasFaith a"
  shows "\<not> (\<forall> a. listedConditions a \<longrightarrow> goodUse a)"
  using assms by blast

lemma a_requirement_of_all_human_acts_also_applies_to_an_oath_but_its_frequency_does_not_decide_its_urgency:
  fixes humanAct oath needsJudgment :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. oath a \<longrightarrow> humanAct a"
    "\<forall> a. humanAct a \<longrightarrow> needsJudgment a"
  shows "\<forall> a. oath a \<longrightarrow> needsJudgment a"
  using assms by blast

definition fits_jeremiahs_rule :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "fits_jeremiahs_rule truth discretion justice = (truth \<and> discretion \<and> justice)"

lemma jeremiahs_three_conditions_have_distinct_failures_of_truth_judgment_and_justice:
  "fits_jeremiahs_rule True True True \<and> \<not> fits_jeremiahs_rule False True True \<and>
    \<not> fits_jeremiahs_rule True False True \<and> \<not> fits_jeremiahs_rule True True False"
  by (simp add: fits_jeremiahs_rule_def)

lemma truth_as_a_condition_of_speech_need_not_make_a_promise_just_in_its_matter:
  fixes truthful justContent goodUse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "truthful oath"
    "\<not> justContent oath"
    "\<forall> a. goodUse a \<longrightarrow> justContent a"
  shows "\<not> (\<forall> a. truthful a \<longrightarrow> goodUse a)"
  using assms by (rule truth_of_an_oath_does_not_make_an_unjust_commitment_good)

lemma devotion_and_faith_can_belong_to_the_sworn_acts_manner_through_discretion:
  fixes properUse discretion faith devotion :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. properUse a \<longrightarrow> discretion a"
    "\<forall> a. discretion a \<longrightarrow> faith a"
    "\<forall> a. discretion a \<longrightarrow> devotion a"
  shows "\<forall> a. properUse a \<longrightarrow> faith a \<and> devotion a"
  using assms by blast

lemma shared_rules_can_require_special_care_when_an_oath_joins_divine_witness_to_fallible_speech:
  fixes invokesGod fallibleSpeech needsSpecialCare :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "invokesGod oath"
    "fallibleSpeech oath"
    "\<forall> a. invokesGod a \<longrightarrow> fallibleSpeech a \<longrightarrow> needsSpecialCare a"
  shows "\<exists> a. invokesGod a \<and> needsSpecialCare a"
  using assms by blast

end
