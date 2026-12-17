theory Aquinas_SupplementProfessionAndBond
  imports Aquinas_SupplementPublicAuthorityAndHomicide
begin

lemma civil_permission_transfers_only_if_divine_and_civil_law_are_compared_with_respect_to_the_same_good:
  fixes vow :: "'e"
    and civilPermission divinePermission :: "'e \<Rightarrow> bool"
  assumes "civilPermission vow"
      "(\<forall> x. civilPermission x \<longrightarrow> divinePermission x)"
  shows "divinePermission vow"
  using assms by blast

lemma rank_in_a_scale_of_goods_does_not_resolve_a_conflict_with_an_existing_obligation:
  fixes marriage religion :: "'e"
    and goodness :: "'e \<Rightarrow> nat"
    and canBar :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "goodness marriage < goodness religion"
      "canBar marriage religion"
  shows "\<not> ((\<forall> x y. goodness x < goodness y \<longrightarrow> \<not> canBar x y))"
  using assms by blast

lemma a_transfer_among_obligations_to_one_person_does_not_cover_a_change_of_creditor:
  fixes firstOrder secondOrder marriage :: "'e"
    and owedTo :: "'e \<Rightarrow> 'e"
  assumes "owedTo firstOrder = owedTo secondOrder"
      "owedTo marriage \<noteq> owedTo firstOrder"
  shows "owedTo marriage \<noteq> owedTo secondOrder"
  using assms by auto

lemma a_duty_of_consent_for_temporal_abstinence_applies_to_the_initial_period_of_a_permanent_vow:
  fixes vow initialInterval :: "'e"
    and includedIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and permitted consent :: "'e \<Rightarrow> bool"
  assumes "includedIn initialInterval vow"
      "(\<forall> x. permitted x \<longrightarrow> consent x)"
      "(\<forall> x y. includedIn x y \<longrightarrow> permitted y \<longrightarrow> permitted x)"
      "\<not> consent initialInterval"
  shows "\<not> permitted vow"
  using assms by blast

lemma a_vow_prejudicing_an_existing_spousal_claim_requires_the_holders_consent:
  fixes vow spouse :: "'e"
    and prejudices consents :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mayVow :: "'e \<Rightarrow> bool"
  assumes "prejudices vow spouse"
      "\<not> consents spouse vow"
      "(\<forall> v p. prejudices v p \<longrightarrow> mayVow v \<longrightarrow> consents p v)"
  shows "\<not> mayVow vow"
  using assms by blast

lemma a_consideration_peculiar_to_the_sacramental_order_invalidates_unrestricted_transfer_from_the_civil_order:
  fixes civil divine :: "'e"
    and considersSacramentalBond :: "'e \<Rightarrow> bool"
  assumes "\<not> considersSacramentalBond civil"
      "considersSacramentalBond divine"
  shows "civil \<noteq> divine"
  using assms by auto

lemma two_goods_may_be_ordered_in_rank_while_their_performance_by_one_agent_is_incompatible:
  fixes obligation vow :: "'e"
    and rankOf :: "'e \<Rightarrow> nat"
    and canFulfillTogether :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rankOf obligation < rankOf vow"
      "\<not> canFulfillTogether obligation vow"
  shows "(\<exists> x y. rankOf x < rankOf y \<and> \<not> canFulfillTogether x y)"
  using assms by blast

lemma one_recipient_across_two_religious_obligations_does_not_identify_that_recipient_with_a_spouse:
  fixes first second domestic :: "'e"
    and owesTo :: "'e \<Rightarrow> 'e"
  assumes "owesTo first = owesTo second"
      "owesTo domestic \<noteq> owesTo second"
  shows "owesTo first \<noteq> owesTo domestic"
  using assms by auto

lemma a_true_sacrament_before_consummation_would_be_fully_indivisible_if_every_true_sacrament_already_signified_the_union_in_the_same_respect:
  fixes marriage :: "'e"
    and trueSacrament signifiesIndivisibleUnion fullyIndivisible :: "'e \<Rightarrow> bool"
  assumes "trueSacrament marriage"
      "(\<forall> x. trueSacrament x \<longrightarrow> signifiesIndivisibleUnion x)"
      "(\<forall> x. signifiesIndivisibleUnion x \<longrightarrow> fullyIndivisible x)"
  shows "fullyIndivisible marriage"
  using assms by blast

lemma the_obligation_claimed_from_present_consent_follows_only_if_the_transfer_is_immediately_unconditional:
  fixes union :: "'e"
    and presentConsent completeTransfer presentlyDue :: "'e \<Rightarrow> bool"
  assumes "presentConsent union"
      "(\<forall> x. presentConsent x \<longrightarrow> completeTransfer x)"
      "(\<forall> x. completeTransfer x \<longrightarrow> presentlyDue x)"
  shows "presentlyDue union"
  using assms by blast

lemma the_gospel_prohibition_supplies_the_major_premise_while_the_status_of_the_particular_separation_remains_at_issue:
  fixes marriage :: "'e"
    and divinelyJoined humanlySeparable :: "'e \<Rightarrow> bool"
  assumes "divinelyJoined marriage"
      "(\<forall> x. divinelyJoined x \<longrightarrow> \<not> humanlySeparable x)"
  shows "\<not> humanlySeparable marriage"
  using assms by blast

lemma the_report_attributed_to_jerome_counters_a_universal_prohibition_on_a_divine_call_from_a_wedding:
  fixes john :: "'e"
    and atWedding called :: "'e \<Rightarrow> bool"
  assumes "atWedding john \<and> called john"
  shows "\<not> ((\<forall> x. atWedding x \<longrightarrow> \<not> called x))"
  using assms by blast

lemma the_two_sacramental_significations_have_distinct_objects_given_the_sources_account_of_grace_and_personal_union:
  fixes unionByGrace unionByAssumption :: "'e"
    and admitsDissolution :: "'e \<Rightarrow> bool"
  assumes "admitsDissolution unionByGrace"
      "\<not> admitsDissolution unionByAssumption"
  shows "unionByGrace \<noteq> unionByAssumption"
  using assms by auto

lemma the_sources_two_month_interval_provides_time_for_each_of_the_three_reasons_it_enumerates:
  fixes deliberation preparation esteem :: "'e"
    and servesDuringInterval :: "nat \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "servesDuringInterval 2 deliberation"
      "servesDuringInterval 2 preparation"
      "servesDuringInterval 2 esteem"
  shows "(\<exists> n. n = 2 \<and> servesDuringInterval n deliberation \<and> servesDuringInterval n preparation \<and> servesDuringInterval n esteem)"
  using assms by blast

lemma first_actuality_and_completion_in_operation_diverge_in_the_unconsummated_case:
  fixes marriage :: "'e"
    and firstActuality secondActuality :: "'e \<Rightarrow> bool"
  assumes "firstActuality marriage"
      "\<not> secondActuality marriage"
  shows "\<not> ((\<forall> x. firstActuality x \<longrightarrow> secondActuality x))"
  using assms by blast

lemma an_existing_bond_bars_another_marriage_but_a_joint_vow_and_a_single_profession_need_not_preserve_it_alike:
  fixes joint unilateral :: "'e"
    and priorBond newMarriageAllowed :: "'e \<Rightarrow> bool"
  assumes "priorBond joint"
      "priorBond joint \<longrightarrow> priorBond unilateral"
      "(\<forall> x. priorBond x \<longrightarrow> \<not> newMarriageAllowed x)"
  shows "\<not> newMarriageAllowed unilateral"
  using assms by blast

lemma permission_to_return_during_the_novitiate_is_incompatible_with_treating_both_spouses_as_already_free_to_contract_again:
  fixes novice :: "'e"
    and canResumeFormerBond freeForNewUnion :: "'e \<Rightarrow> bool"
  assumes "canResumeFormerBond novice"
      "(\<forall> x. canResumeFormerBond x \<longrightarrow> \<not> freeForNewUnion x)"
  shows "\<not> freeForNewUnion novice"
  using assms by blast

lemma the_rejection_of_premature_profession_excludes_release_in_that_case_without_settling_the_effect_of_a_timely_profession:
  fixes early timely :: "'e"
    and validProfession :: "'e \<Rightarrow> bool"
  assumes "\<not> validProfession early"
      "validProfession timely"
  shows "early \<noteq> timely \<and> \<not> ((\<forall> x. \<not> validProfession x))"
  using assms by auto

lemma one_spouse_cannot_impose_on_the_other_an_obligation_to_a_work_of_perfection_merely_by_choosing_that_work:
  fixes continence :: "'e"
    and counsel unilateralPower :: "'e \<Rightarrow> bool"
  assumes "counsel continence"
      "(\<forall> x. counsel x \<longrightarrow> \<not> unilateralPower x)"
  shows "\<not> unilateralPower continence"
  using assms by blast

datatype religious_undertaking = CommonContinence | ReligiousNovice | PrematureProfession | TimelyProfession
fun released_to_remarry_by_profession :: "bool \<Rightarrow> religious_undertaking \<Rightarrow> bool" where
  "released_to_remarry_by_profession consummated TimelyProfession = (\<not> consummated)" |
  "released_to_remarry_by_profession consummated CommonContinence = False" |
  "released_to_remarry_by_profession consummated ReligiousNovice = False" |
  "released_to_remarry_by_profession consummated PrematureProfession = False"
lemma only_a_timely_unilateral_profession_before_consummation_frees_the_other_spouse_to_remarry:
  "released_to_remarry_by_profession consummated undertaking \<longleftrightarrow> (\<not> consummated \<and> undertaking = TimelyProfession)"
  by (cases undertaking) auto

lemma when_neither_spouse_renounces_the_bond_a_joint_vow_leaves_it_in_place:
  fixes husband wife :: "'e"
    and renounces :: "'e \<Rightarrow> bool"
    and bondPersists :: "bool"
  assumes "\<not> renounces husband"
      "\<not> renounces wife"
      "\<not> (renounces husband \<or> renounces wife) \<longrightarrow> bondPersists"
  shows "bondPersists"
  using assms by blast

lemma the_novice_who_has_yet_to_profess_has_not_reached_the_event_that_releases_the_other_spouse:
  fixes novice :: "'e"
    and professed diedToWorld release :: "'e \<Rightarrow> bool"
  assumes "\<not> professed novice"
      "(\<forall> x. diedToWorld x \<longrightarrow> professed x)"
      "(\<forall> x. release x \<longrightarrow> diedToWorld x)"
  shows "\<not> release novice"
  using assms by blast

lemma a_premature_profession_removes_one_obligation_under_the_simple_vow_rule_while_the_impediment_to_remarriage_persists:
  fixes premature simpleVow :: "'e"
    and owesPerformance mayRemarry :: "'e \<Rightarrow> bool"
  assumes "\<not> owesPerformance simpleVow \<and> \<not> mayRemarry simpleVow"
      "owesPerformance premature \<longleftrightarrow> owesPerformance simpleVow"
      "mayRemarry premature \<longleftrightarrow> mayRemarry simpleVow"
  shows "\<not> owesPerformance premature \<and> \<not> mayRemarry premature"
  using assms by blast

end
