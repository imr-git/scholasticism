theory Aquinas_SupplementOathsAndPresumptions
  imports Aquinas_SupplementConsentAndOutwardEvidence
begin

lemma the_prior_sworn_undertaking_defeats_a_later_union_only_if_its_original_object_remains_lawfully_performable:
  fixes formerOath laterUnion :: "'e"
    and permanentlyBinding :: "'e \<Rightarrow> bool"
    and excludes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "permanentlyBinding formerOath"
      "(\<forall> x. permanentlyBinding x \<longrightarrow> excludes x laterUnion)"
  shows "excludes formerOath laterUnion"
  using assms by blast

lemma greater_strength_of_attestation_changes_an_effect_only_if_strength_alone_determines_what_the_utterance_performs:
  fixes presentWord swornFuture :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and effectsMarriage :: "'e \<Rightarrow> bool"
  assumes "strength presentWord < strength swornFuture"
      "effectsMarriage presentWord"
      "(\<forall> x y. strength x < strength y \<longrightarrow> effectsMarriage x \<longrightarrow> effectsMarriage y)"
  shows "effectsMarriage swornFuture"
  using assms by blast

lemma judicial_preference_for_an_oath_can_decide_between_two_claims_only_if_the_evidence_concerns_the_same_issue:
  fixes oath presentWord :: "'e"
    and firstUnion :: "'f"
    and evidenceAbout settlesOver :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and stronger :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "stronger oath presentWord"
      "evidenceAbout oath firstUnion"
      "(\<forall> x y t. stronger x y \<longrightarrow> evidenceAbout x t \<longrightarrow> settlesOver x t)"
  shows "settlesOver oath firstUnion"
  using assms by blast

lemma an_added_effect_entails_marriage_only_if_increased_force_of_the_same_promise_is_excluded_as_an_alternative:
  fixes swornPromise :: "'e"
    and hasFurtherEffect marriage strongerPromise :: "'e \<Rightarrow> bool"
  assumes "hasFurtherEffect swornPromise"
      "(\<forall> x. hasFurtherEffect x \<longrightarrow> marriage x \<or> strongerPromise x)"
      "\<not> strongerPromise swornPromise"
  shows "marriage swornPromise"
  using assms by blast

lemma retaining_the_temporal_meaning_of_a_future_promise_excludes_present_performance_after_confirmation:
  fixes simple sworn :: "'e"
    and meaning :: "'e \<Rightarrow> 'f"
    and futureMeaning :: "'f"
    and marriageNow :: "'e \<Rightarrow> bool"
  assumes "meaning simple = futureMeaning"
      "meaning sworn = meaning simple"
      "(\<forall> x. meaning x = futureMeaning \<longrightarrow> \<not> marriageNow x)"
  shows "\<not> marriageNow sworn"
  using assms by blast

lemma the_need_for_further_constitutive_consent_excludes_the_claim_that_the_prior_oath_already_completed_the_bond:
  fixes oath :: "'e"
    and stillNeedsConsent bondComplete :: "'e \<Rightarrow> bool"
  assumes "stillNeedsConsent oath"
      "(\<forall> x. bondComplete x \<longrightarrow> \<not> stillNeedsConsent x)"
  shows "\<not> bondComplete oath"
  using assms by blast

lemma a_later_change_in_lawful_disposal_can_end_the_duty_of_performing_the_earlier_oaths_object:
  fixes earlier laterTime :: "'e"
    and freelyDisposable lawfulPerformance dutyToPerform :: "'e \<Rightarrow> bool"
  assumes "freelyDisposable earlier \<and> \<not> freelyDisposable laterTime"
      "(\<forall> t. lawfulPerformance t \<longleftrightarrow> freelyDisposable t)"
      "(\<forall> t. dutyToPerform t \<longrightarrow> lawfulPerformance t)"
  shows "lawfulPerformance earlier \<and> \<not> dutyToPerform laterTime"
  using assms by blast

lemma strengthening_warrant_for_the_promised_object_does_not_strengthen_warrant_for_a_different_assertion:
  fixes pledgedFuture existingUnion :: "'e"
    and oathSupports :: "'e \<Rightarrow> bool"
  assumes "oathSupports pledgedFuture"
      "(\<forall> x. oathSupports x \<longrightarrow> x = pledgedFuture)"
      "existingUnion \<noteq> pledgedFuture"
  shows "oathSupports pledgedFuture \<and> \<not> oathSupports existingUnion"
  using assms by blast

lemma one_and_the_same_promised_object_can_carry_greater_liability_for_a_sworn_breach:
  fixes bare sworn :: "'e"
    and promisedObject :: "'e \<Rightarrow> 'f"
    and gravityOfBreach :: "'e \<Rightarrow> nat"
  assumes "promisedObject bare = promisedObject sworn"
      "gravityOfBreach bare < gravityOfBreach sworn"
  shows "promisedObject bare = promisedObject sworn \<and> gravityOfBreach bare \<noteq> gravityOfBreach sworn"
  using assms by auto

lemma consent_by_conduct_makes_a_marriage_only_if_the_conduct_expresses_the_marital_bond_itself:
  fixes act :: "'e"
    and marriage :: "'f"
    and expressesAssentTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and establishesBond :: "'e \<Rightarrow> bool"
  assumes "expressesAssentTo act marriage"
      "(\<forall> x. expressesAssentTo x marriage \<longrightarrow> establishesBond x)"
  shows "establishesBond act"
  using assms by blast

lemma the_evidential_strength_of_a_sign_establishes_actual_consent_only_if_interpretation_constitutes_the_underlying_fact:
  fixes caseAtIssue :: "'e"
    and interpretedConsent actualConsent marriage :: "'e \<Rightarrow> bool"
  assumes "interpretedConsent caseAtIssue"
      "(\<forall> x. interpretedConsent x \<longrightarrow> actualConsent x)"
      "(\<forall> x. actualConsent x \<longrightarrow> marriage x)"
  shows "marriage caseAtIssue"
  using assms by blast

lemma absence_of_fault_in_a_good_faith_party_implies_a_real_marriage_only_if_ignorance_cannot_excuse:
  fixes innocentParty :: "'e"
    and genuinelyMarried atFault :: "'e \<Rightarrow> bool"
  assumes "\<not> atFault innocentParty"
      "(\<forall> x. \<not> genuinelyMarried x \<longrightarrow> atFault x)"
  shows "\<not> \<not> genuinelyMarried innocentParty"
  using assms by blast

lemma restoration_after_deceit_implies_an_existing_first_marriage_only_if_the_specific_remedy_presupposes_that_marriage:
  fixes wrong :: "'e"
    and requiresReparation requiresReturn priorMarriage :: "'e \<Rightarrow> bool"
  assumes "requiresReparation wrong"
      "(\<forall> x. requiresReparation x \<longrightarrow> requiresReturn x)"
      "(\<forall> x. requiresReturn x \<longrightarrow> priorMarriage x)"
  shows "priorMarriage wrong"
  using assms by blast

lemma the_rule_ascribed_to_nicholas_makes_intercourse_insufficient_in_the_absence_of_consent:
  fixes caseAtIssue :: "'e"
    and intercourse consent marriage :: "'e \<Rightarrow> bool"
  assumes "intercourse caseAtIssue"
      "\<not> consent caseAtIssue"
      "(\<forall> x. marriage x \<longrightarrow> consent x)"
  shows "(\<exists> x. intercourse x \<and> \<not> marriage x)"
  using assms by blast

lemma an_operation_is_not_the_efficient_cause_of_the_bond_which_is_prior_to_it_as_its_principle:
  fixes marriage exercise :: "'e"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and efficientlyCauses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "prior marriage exercise"
      "(\<forall> x y. prior x y \<longrightarrow> \<not> prior y x)"
      "(\<forall> x y. efficientlyCauses x y \<longrightarrow> prior x y)"
  shows "\<not> efficientlyCauses exercise marriage"
  using assms by blast

lemma manifest_evidence_of_fraud_defeats_the_presumption_without_manufacturing_or_erasing_an_inward_assent:
  fixes clear suspicious :: evidence_of_conjugal_consent
  assumes "expressed_consent clear" "\<not> evident_consent_fraud clear"
    "expressed_consent suspicious" "evident_consent_fraud suspicious"
  shows "judgment_from_consent_evidence clear \<and> \<not> judgment_from_consent_evidence suspicious \<and>
    (actual_mutual_bond clear first second \<longleftrightarrow> actual_mutual_bond suspicious first second) \<and>
    \<not> actual_mutual_bond clear True False"
  using assms by (simp add: judgment_from_consent_evidence_def actual_mutual_bond_def)

lemma consent_to_the_particular_act_and_a_legal_presumption_of_consent_to_marriage_can_hold_without_actual_marital_consent:
  fixes caseAtIssue :: "'e"
    and consentsToAct presumedMaritalConsent inwardMaritalConsent :: "'e \<Rightarrow> bool"
  assumes "consentsToAct caseAtIssue"
      "presumedMaritalConsent caseAtIssue"
      "\<not> inwardMaritalConsent caseAtIssue"
  shows "\<not> ((\<forall> x. consentsToAct x \<longrightarrow> presumedMaritalConsent x \<longrightarrow> inwardMaritalConsent x))"
  using assms by blast

lemma good_faith_under_apparently_credible_circumstances_can_excuse_one_party_while_deceit_adds_fault_to_the_other:
  fixes deceived deceiver :: "'e"
    and goodFaith evidentFraud intentionalFraud excused liableForDeceit :: "'e \<Rightarrow> bool"
  assumes "goodFaith deceived \<and> \<not> evidentFraud deceived"
      "intentionalFraud deceiver"
      "(\<forall> x. goodFaith x \<longrightarrow> \<not> evidentFraud x \<longrightarrow> excused x)"
      "(\<forall> x. intentionalFraud x \<longrightarrow> liableForDeceit x)"
  shows "excused deceived \<and> liableForDeceit deceiver"
  using assms by blast

lemma a_subsequent_binding_union_can_block_one_form_of_restitution_without_extinguishing_every_avenue_of_reparation:
  fixes earlier laterTime :: "'e"
    and priorRemedyAvailable alternativeReparationDue :: "'e \<Rightarrow> bool"
  assumes "priorRemedyAvailable earlier"
      "\<not> priorRemedyAvailable laterTime \<and> alternativeReparationDue laterTime"
  shows "((\<exists> t. priorRemedyAvailable t)) \<and> ((\<exists> t. \<not> priorRemedyAvailable t \<and> alternativeReparationDue t))"
  using assms by blast

end
