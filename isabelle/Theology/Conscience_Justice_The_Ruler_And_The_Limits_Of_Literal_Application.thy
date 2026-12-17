theory Conscience_Justice_The_Ruler_And_The_Limits_Of_Literal_Application
  imports Equity_Legislative_Intention_And_The_Scope_Of_Judgment_Disputed The_Generality_Of_Civil_Rules_Public_Capacity_And_The_Acts_Of_Virtue
begin

lemma the_lesser_authoritys_inability_to_govern_a_higher_tribunal_excludes_obligation_in_conscience_only_if_it_lacks_a_delegated_ground:
  fixes humanLaw :: "'n"
    and rulesDivineJudgment binds :: "'n \<Rightarrow> bool"
  assumes "\<not> rulesDivineJudgment humanLaw"
    "\<forall> n. binds n \<longrightarrow> rulesDivineJudgment n"
  shows "\<not> binds humanLaw"
  using assms by blast

lemma resistance_to_a_lawful_exercise_of_delegated_authority_can_have_a_moral_consequence_without_giving_a_subordinate_authority_power_over_god:
  fixes caseAct :: "'c"
    and withinCompetence resists violatesHigher answerable :: "'c \<Rightarrow> bool"
  assumes "withinCompetence caseAct \<and> resists caseAct"
    "\<forall> c. withinCompetence c \<longrightarrow> resists c \<longrightarrow> violatesHigher c"
    "\<forall> c. violatesHigher c \<longrightarrow> answerable c"
  shows "violatesHigher caseAct \<and> answerable caseAct"
  using assms by blast

lemma the_tradition_that_voids_a_divine_command_in_matthew_yields_a_counterexample_to_universal_obligation:
  fixes tradition :: "'n"
    and madeByHumans voidsDivine binds :: "'n \<Rightarrow> bool"
  assumes "madeByHumans tradition \<and> voidsDivine tradition"
    "\<forall> n. voidsDivine n \<longrightarrow> \<not> binds n"
  shows "\<not> (\<forall> n. madeByHumans n \<longrightarrow> binds n)"
  using assms by blast

lemma a_rule_contrary_to_a_divine_command_lies_outside_the_authoritys_moral_competence_and_cannot_bind_to_compliance:
  fixes rule :: "'n"
    and contrary compatible binds withinOffice :: "'n \<Rightarrow> bool"
  assumes "contrary rule"
    "\<forall> n. contrary n \<longrightarrow> \<not> compatible n"
    "\<forall> n. binds n \<longrightarrow> compatible n"
    "\<forall> n. withinOffice n \<longrightarrow> compatible n"
  shows "\<not> binds rule \<and> \<not> withinOffice rule"
proof -
  note limit = a_command_contrary_to_divine_good_cannot_bind_to_compliance[where command=rule and contraryToDivine=contrary and compatibleWithDivine=compatible and boundToObey=binds, OF assms(1-3)]
  from limit assms(1,2,4) show ?thesis by blast
qed

lemma isaiahs_unjust_burden_on_the_poor_challenges_a_claim_that_every_enactment_binds_by_its_mere_enactment:
  fixes burden :: "'n"
    and enacted mayDecline mustComply :: "'n \<Rightarrow> bool"
  assumes "enacted burden \<and> mayDecline burden"
    "\<forall> n. mustComply n \<longrightarrow> \<not> mayDecline n"
  shows "\<not> (\<forall> n. enacted n \<longrightarrow> mustComply n)"
  using assms by blast

lemma absence_of_a_duty_from_an_unjust_burden_can_coexist_with_an_independent_reason_to_prevent_a_graver_wrong:
  fixes safe risky :: "'n"
    and unjust dutyFromStatute createsFurtherHarm dutyForOthers :: "'n \<Rightarrow> bool"
  assumes "unjust safe \<and> unjust risky"
    "\<forall> n. unjust n \<longrightarrow> \<not> dutyFromStatute n"
    "\<not> createsFurtherHarm safe \<and> createsFurtherHarm risky"
    "\<forall> n. dutyForOthers n \<longleftrightarrow> createsFurtherHarm n"
  shows "(\<not> dutyFromStatute safe \<and> \<not> dutyForOthers safe) \<and> (\<not> dutyFromStatute risky \<and> dutyForOthers risky)"
  using assms by blast

lemma first_peter_allows_a_conscientious_motive_for_bearing_an_injustice_without_making_the_injustice_itself_just:
  fixes sufferer :: "'p"
    and enduresForConscience wrongSuffered conscientiouslyActs :: "'p \<Rightarrow> bool"
  assumes "enduresForConscience sufferer \<and> wrongSuffered sufferer"
    "\<forall> p. enduresForConscience p \<longrightarrow> conscientiouslyActs p"
  shows "(conscientiouslyActs sufferer \<and> wrongSuffered sufferer) \<and> \<not> (\<forall> p. conscientiouslyActs p \<longrightarrow> \<not> wrongSuffered p)"
  using assms by blast

lemma a_common_purpose_and_a_competent_lawmaker_do_not_make_a_burden_just_if_its_distribution_lacks_proportion:
  fixes equitable unequal :: "'n"
    and common authorized proportionate just :: "'n \<Rightarrow> bool"
  assumes "common equitable \<and> common unequal"
    "authorized equitable \<and> authorized unequal"
    "proportionate equitable \<and> \<not> proportionate unequal"
    "\<forall> n. just n \<longleftrightarrow> common n \<and> authorized n \<and> proportionate n"
  shows "(just equitable \<and> \<not> just unequal) \<and> \<not> (\<forall> n. common n \<longrightarrow> authorized n \<longrightarrow> just n)"
  using assms by blast

lemma the_pauline_statement_that_law_is_not_laid_down_for_the_just_excludes_all_subjection_only_if_these_predicates_coincide:
  fixes justPerson :: "'p"
    and imposed directed :: "'p \<Rightarrow> bool"
  assumes "\<not> imposed justPerson"
    "\<forall> p. directed p \<longrightarrow> imposed p"
  shows "\<not> directed justPerson"
  using assms by blast

lemma a_person_who_fulfills_the_law_willingly_can_be_directed_by_it_while_first_timothy_excludes_coercion_in_that_case:
  fixes justPerson :: "'p"
    and written willing directed coerced :: "'p \<Rightarrow> bool"
  assumes "written justPerson"
    "\<forall> p. written p \<longrightarrow> willing p"
    "\<forall> p. willing p \<longrightarrow> directed p"
    "\<forall> p. coerced p \<longrightarrow> \<not> willing p"
  shows "(directed justPerson \<and> \<not> coerced justPerson) \<and> \<not> (\<forall> p. directed p \<longrightarrow> coerced p)"
proof -
  have w: "willing justPerson" using assms(1,2) by blast
  note hearing = direction_by_law_and_coercion_by_law_differ[where a=justPerson and followsWillingly=willing and directed=directed and coerced=coerced, OF w assms(3,4)]
  from hearing show ?thesis by blast
qed

lemma the_private_law_of_the_spirit_excludes_every_public_requirement_only_if_the_canon_applies_to_all_public_matters_without_qualification:
  fixes believer :: "'p"
    and spiritLed underPrivate publiclyConstrained :: "'p \<Rightarrow> bool"
  assumes "spiritLed believer"
    "\<forall> p. spiritLed p \<longrightarrow> underPrivate p"
    "\<forall> p. underPrivate p \<longrightarrow> \<not> publiclyConstrained p"
  shows "\<not> publiclyConstrained believer"
  using assms by blast

lemma direction_by_the_spirit_can_require_obedience_to_one_human_rule_and_preclude_obedience_to_another_that_conflicts_with_it:
  fixes justRule conflictingRule :: "'n"
    and human consistent commandedToObey :: "'n \<Rightarrow> bool"
  assumes "human justRule \<and> human conflictingRule"
    "consistent justRule \<and> \<not> consistent conflictingRule"
    "\<forall> n. human n \<longrightarrow> consistent n \<longrightarrow> commandedToObey n"
    "\<forall> n. commandedToObey n \<longrightarrow> consistent n"
  shows "(commandedToObey justRule \<and> \<not> commandedToObey conflictingRule) \<and> \<not> (\<forall> n. human n \<longrightarrow> \<not> commandedToObey n)"
  using assms by blast

lemma the_roman_jurists_immunity_of_the_prince_would_remove_every_obligation_only_if_all_direction_were_coercive:
  fixes prince :: "'p"
    and coercible directed :: "'p \<Rightarrow> bool"
  assumes "\<not> coercible prince"
    "\<forall> p. directed p \<longrightarrow> coercible p"
  shows "\<not> directed prince"
  using assms by blast

lemma the_royal_defendants_lack_of_a_human_judge_does_not_remove_his_accountability_before_god_or_the_laws_direction_over_his_acts:
  fixes king :: "'p"
    and judgedByHuman judgedByGod setsRule owesObservance :: "'p \<Rightarrow> bool"
  assumes "\<not> judgedByHuman king"
    "judgedByGod king"
    "setsRule king"
    "\<forall> p. setsRule p \<longrightarrow> owesObservance p"
  shows "(\<not> judgedByHuman king \<and> judgedByGod king \<and> owesObservance king) \<and> \<not> (\<forall> p. \<not> judgedByHuman p \<longrightarrow> \<not> owesObservance p)"
  using assms by blast

lemma the_universal_exhortation_in_romans_carries_a_person_to_the_law_of_the_authority_having_jurisdiction_over_that_person:
  fixes person :: "'p"
    and authority :: "'g"
    and law :: "'n"
    and subjectTo :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and issued :: "'g \<Rightarrow> 'n \<Rightarrow> bool"
    and directed :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "subjectTo person authority"
    "issued authority law"
    "\<forall> p g n. subjectTo p g \<longrightarrow> issued g n \<longrightarrow> directed p n"
  shows "directed person law"
  using assms by blast

lemma augustines_restriction_on_judging_an_established_law_would_exclude_equitable_application_if_every_exception_were_a_revision:
  fixes judge :: "'p"
    and rule :: "'n"
    and commissioned mayRevise decidesException :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "commissioned judge rule"
    "\<not> mayRevise judge rule"
    "\<forall> p n. decidesException p n \<longrightarrow> mayRevise p n"
  shows "\<not> (\<forall> p n. commissioned p n \<longrightarrow> mayRevise p n) \<and> \<not> decidesException judge rule"
proof -
  note restriction = augustines_distinction_between_applying_an_established_law_and_revising_it_survives_in_the_objection[where judge=judge and law=rule and chargedWithApplication=commissioned and mayRevise=mayRevise, OF assms(1,2)]
  from restriction assms(2,3) show ?thesis by blast
qed

lemma a_judgment_that_the_words_do_not_fit_an_emergency_can_leave_the_general_law_still_valid:
  fixes emergency :: "'c"
    and literalHarms urgent cannotConsult exemptLiteral :: "'c \<Rightarrow> bool"
    and ruleRemainsValid :: "bool"
  assumes "literalHarms emergency"
    "urgent emergency"
    "\<forall> c. urgent c \<longrightarrow> cannotConsult c"
    "\<forall> c. literalHarms c \<longrightarrow> cannotConsult c \<longrightarrow> exemptLiteral c"
    "ruleRemainsValid"
  shows "(exemptLiteral emergency \<and> ruleRemainsValid) \<and> \<not> (\<forall> c. exemptLiteral c \<longrightarrow> \<not> ruleRemainsValid)"
proof -
  note urgent_case = urgent_exception_follows_the_purpose_of_the_common_rule[where emergency=emergency and literalHarms=literalHarms and urgent=urgent and cannotConsult=cannotConsult and exemptLiteral=exemptLiteral, OF assms(1-4)]
  from urgent_case assms(5) show ?thesis by blast
qed

lemma the_reservation_of_authoritative_interpretation_to_a_lawmaker_yields_a_ban_on_every_subjects_case_judgment_only_if_the_two_acts_are_identical:
  fixes subject :: "'p"
    and legislates formallyInterprets followsIntent :: "'p \<Rightarrow> bool"
  assumes "\<not> legislates subject"
    "\<forall> p. formallyInterprets p \<longrightarrow> legislates p"
    "\<forall> p. followsIntent p \<longrightarrow> formallyInterprets p"
  shows "\<not> followsIntent subject"
  using assms by blast

lemma a_manifest_exception_and_a_doubtful_case_give_different_conditions_for_private_judgment_and_consultation:
  fixes apparent doubtfulCase :: "'c"
    and manifest doubtful requiresInterpretation followsWordsOrConsults :: "'c \<Rightarrow> bool"
  assumes "manifest apparent"
    "\<forall> c. manifest c \<longrightarrow> \<not> doubtful c"
    "\<forall> c. requiresInterpretation c \<longrightarrow> doubtful c"
    "doubtful doubtfulCase"
    "\<forall> c. doubtful c \<longrightarrow> followsWordsOrConsults c"
  shows "\<not> requiresInterpretation apparent \<and> followsWordsOrConsults doubtfulCase \<and> apparent \<noteq> doubtfulCase"
proof -
  note restriction = manifest_application_and_authoritative_interpretation_in_doubt_have_different_conditions[where caseAct=apparent and manifest=manifest and doubtful=doubtful and requiresInterpretation=requiresInterpretation, OF assms(1-3)]
  from restriction assms(1,2,4,5) show ?thesis by auto
qed

lemma the_wisdom_of_lawgivers_entails_verbal_exhaustiveness_only_if_a_wise_person_specifies_every_case_in_advance:
  fixes legislator :: "'p"
    and wise :: "'p \<Rightarrow> bool"
    and expresses :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "wise legislator"
    "\<forall> p. wise p \<longrightarrow> (\<forall> c. expresses p c)"
  shows "\<forall> c. expresses legislator c"
  using assms by blast

lemma the_reason_to_omit_a_rare_case_from_general_wording_can_persist_even_if_the_case_has_been_foreseen:
  fixes rare :: "'c"
    and foreseen ordinarilyOccurs expresslyCovered :: "'c \<Rightarrow> bool"
  assumes "foreseen rare"
    "\<not> ordinarilyOccurs rare"
    "\<forall> c. expresslyCovered c \<longrightarrow> ordinarilyOccurs c"
  shows "(foreseen rare \<and> \<not> expresslyCovered rare) \<and> \<not> (\<forall> c. foreseen c \<longrightarrow> expresslyCovered c)"
  using assms by blast

lemma hilarys_rule_for_reading_words_in_light_of_the_reason_for_speaking_places_a_condition_on_the_choice_between_two_interpretations:
  fixes fitted unfitted :: "'i"
    and fitsWords fitsPurpose admissible :: "'i \<Rightarrow> bool"
  assumes "fitsWords fitted \<and> fitsWords unfitted"
    "fitsPurpose fitted \<and> \<not> fitsPurpose unfitted"
    "\<forall> i. admissible i \<longleftrightarrow> fitsWords i \<and> fitsPurpose i"
  shows "(admissible fitted \<and> \<not> admissible unfitted) \<and> \<not> (\<forall> i. fitsWords i \<longrightarrow> admissible i)"
  using assms by blast

end
