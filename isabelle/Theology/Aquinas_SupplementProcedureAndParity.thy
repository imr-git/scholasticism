theory Aquinas_SupplementProcedureAndParity
  imports Aquinas_SupplementGroundsAndCorrection
begin

lemma a_general_rule_could_be_executed_without_another_judgment_only_if_it_were_already_a_sentence_on_the_particular_facts:
  fixes gospelRule :: "'e"
    and individualSentence directlyExecutable :: "'e \<Rightarrow> bool"
  assumes "individualSentence gospelRule"
      "(\<forall> x. individualSentence x \<longrightarrow> directlyExecutable x)"
  shows "directlyExecutable gospelRule"
  using assms by blast

lemma josephs_intention_is_a_counterexample_only_if_it_concerns_the_same_ground_as_the_proposed_divorce:
  fixes joseph :: "'e"
    and intendedPrivateDeparture basedOnAdultery :: "'e \<Rightarrow> bool"
  assumes "intendedPrivateDeparture joseph"
      "\<not> basedOnAdultery joseph"
  shows "\<not> ((\<forall> x. intendedPrivateDeparture x \<longrightarrow> basedOnAdultery x))"
  using assms by blast

lemma loss_of_a_claim_by_voluntary_reconciliation_makes_interim_abstention_intelligible_before_a_public_sentence:
  fixes beforeJudgment :: "'e"
    and voluntaryReconciliation claimPreserved :: "'e \<Rightarrow> bool"
  assumes "claimPreserved beforeJudgment"
      "(\<forall> x. voluntaryReconciliation x \<longrightarrow> \<not> claimPreserved x)"
  shows "\<not> voluntaryReconciliation beforeJudgment"
  using assms by blast

lemma secrecy_supports_the_objection_only_if_every_covert_offense_is_legally_unprovable:
  fixes offense :: "'e"
    and covert provable broughtToCourt :: "'e \<Rightarrow> bool"
  assumes "covert offense"
      "(\<forall> x. covert x \<longrightarrow> \<not> provable x)"
      "(\<forall> x. broughtToCourt x \<longrightarrow> provable x)"
  shows "\<not> broughtToCourt offense"
  using assms by blast

lemma an_accuser_who_desires_separation_would_gain_the_same_outcome_from_a_reversed_separation_order:
  fixes separationInAccusersFavor reversedSeparation :: "'e"
    and achievesSeparation :: "'e \<Rightarrow> bool"
  assumes "achievesSeparation separationInAccusersFavor"
      "achievesSeparation reversedSeparation"
  shows "\<not> ((\<forall> x. achievesSeparation x \<longrightarrow> x \<noteq> reversedSeparation)) \<and> achievesSeparation separationInAccusersFavor"
  using assms by auto

lemma an_unqualified_requirement_of_prior_private_admonition_would_apply_to_a_spouse_as_well_as_a_stranger:
  fixes spouse :: "'e"
    and formalReport admonition :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. formalReport x \<longrightarrow> admonition x)"
      "formalReport spouse"
  shows "admonition spouse"
  using assms by blast

lemma a_private_decree_cannot_be_justified_if_it_would_be_an_act_of_self_vindication:
  fixes decree :: "'e"
    and selfVindication admissible :: "'e \<Rightarrow> bool"
  assumes "selfVindication decree"
      "(\<forall> x. selfVindication x \<longrightarrow> \<not> admissible x)"
  shows "\<not> admissible decree"
  using assms by blast

lemma the_accusing_spouse_is_excluded_as_judge_in_the_same_case:
  fixes husband proceeding :: "'e"
    and accuses judges :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "accuses husband proceeding"
      "(\<forall> x c. accuses x c \<longrightarrow> \<not> judges x c)"
  shows "\<not> judges husband proceeding"
  using assms by blast

lemma deriving_a_particular_sentence_requires_a_rule_a_found_fact_and_an_application_of_that_rule_to_that_fact:
  fixes law fact :: "'e"
    and promulgated foundFact canApply :: "'e \<Rightarrow> bool"
    and sentenceAvailable :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "promulgated law"
      "foundFact fact"
      "promulgated law \<longrightarrow> canApply law"
      "(\<forall> x y. canApply x \<longrightarrow> foundFact y \<longrightarrow> sentenceAvailable x y)"
  shows "sentenceAvailable law fact"
  using assms by blast

lemma the_reverence_reading_and_the_difference_between_the_two_proceedings_supply_independent_limits_to_the_analogy:
  fixes joseph earlier later :: "'e"
    and motivesOfReverence suspectsAdultery permitsCapitalSentence :: "'e \<Rightarrow> bool"
  assumes "motivesOfReverence joseph \<and> \<not> suspectsAdultery joseph"
      "permitsCapitalSentence earlier \<and> \<not> permitsCapitalSentence later"
  shows "((\<exists> x. motivesOfReverence x \<and> \<not> suspectsAdultery x)) \<and> earlier \<noteq> later"
  using assms by auto

lemma performance_compelled_by_the_tribunal_is_compatible_with_retaining_the_claim_that_voluntary_reconciliation_would_waive:
  fixes ordered voluntary :: "'e"
    and retainsClaim :: "'e \<Rightarrow> bool"
  assumes "retainsClaim ordered"
      "\<not> retainsClaim voluntary"
  shows "ordered \<noteq> voluntary"
  using assms by auto

lemma the_sources_two_accepted_kinds_of_evidence_defeat_an_absolute_claim_that_no_case_can_be_proved:
  fixes witnessed circumstantial :: "'e"
    and directWitness strongPresumption accepted :: "'e \<Rightarrow> bool"
  assumes "directWitness witnessed"
      "strongPresumption circumstantial"
      "(\<forall> x. directWitness x \<longrightarrow> accepted x)"
      "(\<forall> x. strongPresumption x \<longrightarrow> accepted x)"
  shows "accepted witnessed \<and> accepted circumstantial"
  using assms by blast

lemma formal_registration_is_common_to_both_proceedings_while_the_counterpenalty_belongs_only_to_the_secular_punitive_case:
  fixes ecclesial secular :: "'e"
    and registration counterpenalty :: "'e \<Rightarrow> bool"
  assumes "registration ecclesial \<and> \<not> counterpenalty ecclesial"
      "registration secular \<and> counterpenalty secular"
  shows "(registration ecclesial \<and> registration secular) \<and> ecclesial \<noteq> secular"
  using assms by auto

datatype ecclesial_proceeding = EcclesialInquiry | EcclesialAccusation | EcclesialDenunciation
datatype procedural_requirement = PublicOutcry | FormalRegistration | FraternalCorrection
fun initial_requirement :: "ecclesial_proceeding \<Rightarrow> procedural_requirement" where
 "initial_requirement EcclesialInquiry = PublicOutcry" |
 "initial_requirement EcclesialAccusation = FormalRegistration" |
 "initial_requirement EcclesialDenunciation = FraternalCorrection"
lemma inquiry_accusation_and_denunciation_have_three_different_procedural_prerequisites:
 "initial_requirement left = initial_requirement right \<longleftrightarrow> left = right"
 by (cases left; cases right) auto

lemma an_asymmetry_in_ancient_repudiation_entails_the_same_asymmetry_in_later_separation_only_if_the_entitlements_transfer:
  fixes wife :: "'e"
    and earlierPower laterPower :: "'e \<Rightarrow> bool"
  assumes "\<not> earlierPower wife"
      "(\<forall> x. laterPower x \<longrightarrow> earlierPower x)"
  shows "\<not> laterPower wife"
  using assms by blast

lemma a_historical_asymmetry_in_plural_marriages_does_not_by_itself_determine_eligibility_for_judicial_separation:
  fixes husband wife :: "'e"
    and pluralUnionEverAllowed maySeekSeparation :: "'e \<Rightarrow> bool"
  assumes "pluralUnionEverAllowed husband \<and> \<not> pluralUnionEverAllowed wife"
      "maySeekSeparation husband \<and> maySeekSeparation wife"
  shows "\<not> ((\<forall> x. maySeekSeparation x \<longrightarrow> pluralUnionEverAllowed x)) \<and> maySeekSeparation husband"
  using assms by blast

lemma a_difference_in_harm_to_one_good_can_coexist_with_an_equal_breach_of_fidelity:
  fixes husband wife :: "'e"
    and harmToDescent harmToFidelity :: "'e \<Rightarrow> nat"
  assumes "harmToDescent husband < harmToDescent wife"
      "harmToFidelity husband = harmToFidelity wife"
  shows "\<not> ((\<forall> x y. harmToDescent x < harmToDescent y \<longrightarrow> harmToFidelity x < harmToFidelity y))"
  using assms by (metis less_irrefl)

lemma greater_household_responsibility_could_give_greater_judicial_power_only_if_governance_entails_jurisdiction:
  fixes husband :: "'e"
    and householdGovernor judgeOfSpouse :: "'e \<Rightarrow> bool"
  assumes "householdGovernor husband"
      "\<not> judgeOfSpouse husband"
  shows "\<not> ((\<forall> x. householdGovernor x \<longrightarrow> judgeOfSpouse x))"
  using assms by blast

lemma the_first_contrary_depends_on_an_independent_premise_comparing_fragility_before_it_can_infer_an_unequal_penalty:
  fixes husband wife :: "'e"
    and presumedFragility groundsForLeniency :: "'e \<Rightarrow> nat"
  assumes "presumedFragility husband < presumedFragility wife"
      "(\<forall> x y. presumedFragility x < presumedFragility y \<longrightarrow> groundsForLeniency x < groundsForLeniency y)"
  shows "groundsForLeniency husband < groundsForLeniency wife"
  using assms by blast

lemma a_heightened_duty_to_correct_is_an_aggravating_circumstance_only_under_the_contrarys_principle_relating_office_to_blame:
  fixes husband wife :: "'e"
    and dutyToCorrect aggravation :: "'e \<Rightarrow> nat"
  assumes "dutyToCorrect wife < dutyToCorrect husband"
      "(\<forall> x y. dutyToCorrect x < dutyToCorrect y \<longrightarrow> aggravation x < aggravation y)"
  shows "aggravation wife < aggravation husband"
  using assms by blast

lemma the_earlier_permission_described_as_a_response_to_danger_does_not_determine_which_spouse_may_later_bring_a_judicial_claim:
  fixes oldRule newRule :: "'e"
    and meansOfPreventingHomicide reciprocityInJudgment :: "'e \<Rightarrow> bool"
  assumes "meansOfPreventingHomicide oldRule"
      "\<not> reciprocityInJudgment oldRule"
      "reciprocityInJudgment newRule"
  shows "((\<exists> x. meansOfPreventingHomicide x \<and> \<not> reciprocityInJudgment x)) \<and> oldRule \<noteq> newRule"
  using assms by auto

lemma two_different_grades_of_wrong_can_both_meet_the_same_sufficient_threshold:
  fixes threshold husband wife :: "nat"
  assumes "threshold \<le> husband"
      "husband < wife"
  shows "threshold \<le> husband \<and> threshold \<le> wife \<and> husband \<noteq> wife"
  using assms by arith

lemma household_governance_does_not_make_either_spouse_the_judge_of_the_other:
  fixes husband wife :: "'e"
    and mayJudge :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> mayJudge husband wife"
      "\<not> mayJudge wife husband"
  shows "\<not> (mayJudge husband wife \<or> mayJudge wife husband)"
  using assms by blast

lemma opposed_comparisons_of_simple_fornication_and_injury_to_marriage_are_logically_consistent_when_the_respects_differ:
  fixes husband wife :: "'e"
    and assessedSimpleWrong assessedMaritalInjury :: "'e \<Rightarrow> nat"
  assumes "assessedSimpleWrong wife < assessedSimpleWrong husband"
      "assessedMaritalInjury husband < assessedMaritalInjury wife"
  shows "\<not> ((\<forall> x y. assessedSimpleWrong x < assessedSimpleWrong y \<longrightarrow> assessedMaritalInjury x \<le> assessedMaritalInjury y))"
  using assms by (meson leD)

lemma adding_a_circumstance_that_changes_the_moral_species_can_outweigh_the_aggravation_attributed_to_household_office:
  fixes officeAggravation injuryAsInjustice :: "nat"
  assumes "officeAggravation < injuryAsInjustice"
  shows "\<not> injuryAsInjustice \<le> officeAggravation"
  using assms by arith

end
