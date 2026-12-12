theory Aquinas_SupplementMutualAndExpressedConsent
  imports Aquinas_SupplementRelationAndDefinitionOfMarriage
begin

lemma divine_institution_excludes_human_consent_only_if_it_excludes_the_operation_of_every_secondary_cause:
  fixes marriage :: "'e"
    and divinelyInstituted causedThroughHumanWill :: "'e \<Rightarrow> bool"
  assumes "divinelyInstituted marriage"
      "(\<forall> x. divinelyInstituted x \<longrightarrow> \<not> causedThroughHumanWill x)"
  shows "\<not> causedThroughHumanWill marriage"
  using assms by blast

lemma identity_of_consent_with_marriage_would_exclude_its_efficient_causation_by_consent:
  fixes consent marriage :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "consent = marriage"
      "(\<forall> x. \<not> causes x x)"
  shows "\<not> causes consent marriage"
  using assms by blast

lemma the_two_consents_would_conflict_with_unity_of_cause_if_one_effect_had_to_have_exactly_one_bearer_of_consent:
  fixes first second :: "'e"
    and union :: "'f"
    and consentsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "consentsTo first union \<and> consentsTo second union"
  shows "\<not> ((\<forall> x y. consentsTo x union \<longrightarrow> consentsTo y union \<longrightarrow> x = y))"
  using assms by blast

lemma the_will_account_allows_a_marriage_effected_without_prior_bodily_union:
  fixes union :: "'e"
    and mutualWill bodilyUnion marriage :: "'e \<Rightarrow> bool"
  assumes "mutualWill union"
      "\<not> bodilyUnion union"
      "(\<forall> x. mutualWill x \<longrightarrow> marriage x)"
  shows "(\<exists> x. marriage x \<and> \<not> bodilyUnion x)"
  using assms by blast

lemma reciprocal_rights_over_matters_previously_within_each_persons_disposal_require_consent_on_both_sides:
  fixes first second :: "'e"
    and gainsRight consentOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "gainsRight first second \<and> gainsRight second first"
      "(\<forall> x y. gainsRight x y \<longrightarrow> consentOf y x)"
  shows "consentOf first second \<and> consentOf second first"
  using assms by blast

lemma an_instrumental_efficacy_derived_from_institution_is_compatible_with_divine_principal_causation:
  fixes divinePower humanConsent :: "'e"
    and principal instrument receivesEfficacy :: "'e \<Rightarrow> bool"
  assumes "principal divinePower"
      "receivesEfficacy humanConsent"
      "(\<forall> x. receivesEfficacy x \<longrightarrow> instrument x)"
  shows "((\<exists> x. principal x)) \<and> ((\<exists> x. instrument x \<and> receivesEfficacy x))"
  using assms by blast

lemma what_signifies_the_will_of_christ_can_cause_the_marital_union_without_being_identical_with_that_union:
  fixes consent humanBond christsWill :: "'e"
    and signifies causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies consent christsWill"
      "causes consent humanBond"
      "(\<forall> x. \<not> causes x x)"
  shows "signifies consent christsWill \<and> consent \<noteq> humanBond"
  using assms by metis

lemma two_persons_can_each_consent_to_one_relationship_while_their_individual_acts_remain_distinct:
  assumes "first \<noteq> second" "consents first relationship \<and> consents second relationship"
  shows "(\<exists> target. consents first target \<and> consents second target) \<and>
    (first, relationship) \<noteq> (second, relationship) \<and> snd (first, relationship) = snd (second, relationship)"
  using assms(2) one_numerical_end_has_two_distinct_subject_borne_relations_when_the_two_bearers_differ[OF assms(1), of relationship] by blast

lemma an_unexpressed_vow_supports_an_unexpressed_marriage_only_under_a_rule_shared_across_the_two_obligations:
  fixes vow marriage :: "'e"
    and bindsWithoutExpression :: "'e \<Rightarrow> bool"
  assumes "bindsWithoutExpression vow"
      "bindsWithoutExpression vow \<longrightarrow> bindsWithoutExpression marriage"
  shows "bindsWithoutExpression marriage"
  using assms by blast

lemma a_genuine_agreement_by_people_without_common_spoken_words_rules_out_a_strictly_vocal_requirement:
  fixes agreement :: "'e"
    and marriage sharedSpeech :: "'e \<Rightarrow> bool"
  assumes "marriage agreement \<and> \<not> sharedSpeech agreement"
  shows "\<not> ((\<forall> x. marriage x \<longrightarrow> sharedSpeech x))"
  using assms by blast

lemma the_case_of_silence_excludes_a_requirement_of_personally_uttered_words_if_the_other_conditions_are_met:
  fixes caseAtIssue :: "'e"
    and valid personallySpoken :: "'e \<Rightarrow> bool"
  assumes "valid caseAtIssue \<and> \<not> personallySpoken caseAtIssue"
  shows "\<not> ((\<forall> x. valid x \<longrightarrow> personallySpoken x))"
  using assms by blast

lemma the_sacramental_requirement_of_a_sensible_sign_requires_some_perceptible_expression_of_consent:
  fixes marriage :: "'e"
    and sacrament :: "'e \<Rightarrow> bool"
    and sensibleSignOf expressesConsent :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sacrament marriage"
      "(\<forall> x. sacrament x \<longrightarrow> (\<exists> s. sensibleSignOf s x))"
      "(\<forall> s. sensibleSignOf s marriage \<longrightarrow> expressesConsent s marriage)"
  shows "(\<exists> s. expressesConsent s marriage)"
  using assms by blast

lemma a_bilateral_contract_requires_expression_on_both_sides_under_the_mutual_obligation_rule:
  fixes first second :: "'e"
    and contract tellsWillTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "contract first second"
      "(\<forall> x y. contract x y \<longrightarrow> tellsWillTo x y \<and> tellsWillTo y x)"
  shows "tellsWillTo first second \<and> tellsWillTo second first"
  using assms by blast

lemma an_unexpressed_spiritual_vow_can_bind_while_mutual_sacramental_obligation_remains_subject_to_manifestation:
  fixes vow marriage :: "'e"
    and spirituallyBinds contractual requiresManifestation :: "'e \<Rightarrow> bool"
  assumes "spirituallyBinds vow \<and> \<not> requiresManifestation vow"
      "contractual marriage"
      "(\<forall> x. contractual x \<longrightarrow> requiresManifestation x)"
  shows "((\<exists> x. spirituallyBinds x \<and> \<not> requiresManifestation x)) \<and> requiresManifestation marriage"
  using assms by blast

lemma a_gesture_that_expresses_each_partys_will_satisfies_the_shared_sign_requirement_when_speech_is_unavailable:
  fixes first second :: "'e"
    and firstGesture secondGesture :: "'f"
    and conveys :: "'f \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
    and expressesTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conveys firstGesture first second \<and> conveys secondGesture second first"
      "(\<forall> s x y. conveys s x y \<longrightarrow> expressesTo x y)"
  shows "expressesTo first second \<and> expressesTo second first"
  using assms by blast

lemma parental_words_supply_evidence_of_the_daughters_own_will_only_given_the_authors_contextual_presumption:
  fixes bride :: "'e"
    and freeAssentPresumed publicSignForAssent :: "'e \<Rightarrow> bool"
    and parentsSpeak noContradiction :: "bool"
  assumes "parentsSpeak \<and> noContradiction"
      "parentsSpeak \<longrightarrow> noContradiction \<longrightarrow> freeAssentPresumed bride"
      "(\<forall> x. freeAssentPresumed x \<longrightarrow> publicSignForAssent x)"
  shows "publicSignForAssent bride"
  using assms by blast

lemma the_temporal_analogy_requires_a_future_utterance_at_fulfillment_that_the_original_promise_does_not_itself_supply:
  fixes current laterTime :: "'e"
    and bindingUtteranceAt marriageAt :: "'e \<Rightarrow> bool"
  assumes "bindingUtteranceAt current"
      "bindingUtteranceAt current \<longrightarrow> bindingUtteranceAt laterTime"
      "(\<forall> t. bindingUtteranceAt t \<longrightarrow> marriageAt t)"
  shows "marriageAt laterTime"
  using assms by blast

lemma equivalence_of_tenses_in_marriage_would_follow_if_the_civil_comparison_really_preserved_the_same_transfer:
  fixes civil marriage :: "'e"
    and samePowerInBothTenses :: "'e \<Rightarrow> bool"
  assumes "samePowerInBothTenses civil"
      "samePowerInBothTenses civil \<longrightarrow> samePowerInBothTenses marriage"
  shows "samePowerInBothTenses marriage"
  using assms by blast

lemma future_words_in_religious_profession_support_the_objection_only_if_their_object_is_the_bond_itself:
  fixes profession marriage :: "'e"
    and futureWordsMakeBond :: "'e \<Rightarrow> bool"
  assumes "futureWordsMakeBond profession"
      "futureWordsMakeBond profession \<longrightarrow> futureWordsMakeBond marriage"
  shows "futureWordsMakeBond marriage"
  using assms by blast

lemma recognition_of_a_later_present_marriage_excludes_an_earlier_surviving_marriage_in_the_same_case:
  fixes first second :: "'e"
    and recognizedAsWife :: "'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "recognizedAsWife second"
      "(\<forall> x y. recognizedAsWife x \<longrightarrow> recognizedAsWife y \<longrightarrow> x = y)"
  shows "\<not> recognizedAsWife first"
  using assms by blast

lemma a_future_promise_to_contract_is_an_instance_of_an_undertaking_whose_performance_remains_outstanding:
  fixes promise :: "'e"
    and undertaking performanceNow :: "'e \<Rightarrow> bool"
  assumes "undertaking promise"
      "(\<forall> x. undertaking x \<longrightarrow> \<not> performanceNow x)"
  shows "\<not> performanceNow promise"
  using assms by blast

lemma a_current_utterance_with_a_later_target_does_not_have_the_temporal_alignment_of_present_consent:
  fixes presentWords futureWords :: "'e"
    and utteredAt target :: "'e \<Rightarrow> nat"
  assumes "utteredAt presentWords = target presentWords"
      "utteredAt futureWords < target futureWords"
  shows "utteredAt presentWords = target presentWords \<and> utteredAt futureWords \<noteq> target futureWords"
  using assms by auto

lemma a_promise_of_a_gift_can_bind_the_promisor_without_currently_transferring_control_of_the_thing:
  fixes futureGift presentGift :: "'e"
    and commits transfersNow :: "'e \<Rightarrow> bool"
  assumes "commits futureGift \<and> \<not> transfersNow futureGift"
      "transfersNow presentGift"
  shows "((\<exists> x. commits x \<and> \<not> transfersNow x)) \<and> ((\<exists> x. transfersNow x))"
  using assms by blast

lemma a_future_undertaking_to_obey_can_belong_to_a_present_profession_while_a_future_promise_of_profession_leaves_the_status_unacquired:
  fixes professed intending :: "'e"
    and promisesFutureActs isMember :: "'e \<Rightarrow> bool"
  assumes "promisesFutureActs professed \<and> isMember professed"
      "promisesFutureActs intending \<and> \<not> isMember intending"
  shows "\<not> ((\<forall> x. promisesFutureActs x \<longrightarrow> isMember x)) \<and> ((\<exists> x. isMember x \<and> promisesFutureActs x))"
  using assms by blast

end
