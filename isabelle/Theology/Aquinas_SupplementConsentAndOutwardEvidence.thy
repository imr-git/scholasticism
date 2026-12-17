theory Aquinas_SupplementConsentAndOutwardEvidence
  imports Aquinas_SupplementMutualAndExpressedConsent
begin

lemma preventing_gain_from_fraud_supports_an_internal_bond_only_if_every_other_sanction_depends_on_such_a_bond:
  fixes deceiver :: "'e"
    and fraudulent evadesConsequences boundInConscience :: "'e \<Rightarrow> bool"
  assumes "fraudulent deceiver"
      "(\<forall> x. fraudulent x \<longrightarrow> \<not> evadesConsequences x)"
      "(\<forall> x. \<not> boundInConscience x \<longrightarrow> evadesConsequences x)"
  shows "\<not> \<not> boundInConscience deceiver"
  using assms by blast

lemma unknown_inward_assent_would_imply_fault_in_the_innocent_person_only_if_reasonable_reliance_were_insufficient:
  fixes honestParty :: "'e"
    and knowsOtherAssent blameworthy :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsOtherAssent honestParty"
      "(\<forall> x. \<not> knowsOtherAssent x \<longrightarrow> blameworthy x)"
  shows "blameworthy honestParty"
  using assms by blast

lemma an_external_order_to_observe_the_first_union_entails_its_inward_validity_only_if_judgments_invariably_recover_the_facts:
  fixes first :: "'e"
    and externallyOrdered inwardlyValid :: "'e \<Rightarrow> bool"
  assumes "externallyOrdered first"
      "(\<forall> x. externallyOrdered x \<longrightarrow> inwardlyValid x)"
  shows "inwardlyValid first"
  using assms by blast

lemma the_decretals_consent_requirement_excludes_a_bond_despite_other_external_acts:
  fixes caseAtIssue :: "'e"
    and hasConsent ceremonies completeBond :: "'e \<Rightarrow> bool"
  assumes "ceremonies caseAtIssue"
      "\<not> hasConsent caseAtIssue"
      "(\<forall> x. completeBond x \<longrightarrow> hasConsent x)"
  shows "ceremonies caseAtIssue \<and> \<not> completeBond caseAtIssue"
  using assms by blast

lemma absence_of_inward_consent_precludes_the_intention_required_for_a_sacrament_in_the_case_of_simulation:
  fixes caseAtIssue :: "'e"
    and inwardAssent intendsMarriage sacramentalBond :: "'e \<Rightarrow> bool"
  assumes "\<not> inwardAssent caseAtIssue"
      "(\<forall> x. intendsMarriage x \<longrightarrow> inwardAssent x)"
      "(\<forall> x. sacramentalBond x \<longrightarrow> intendsMarriage x)"
  shows "\<not> sacramentalBond caseAtIssue"
  using assms by blast

record evidence_of_conjugal_consent =
  expressed_consent :: bool
  evident_consent_fraud :: bool

definition judgment_from_consent_evidence :: "evidence_of_conjugal_consent \<Rightarrow> bool" where
  "judgment_from_consent_evidence e \<longleftrightarrow> expressed_consent e \<and> \<not> evident_consent_fraud e"
definition actual_mutual_bond :: "evidence_of_conjugal_consent \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "actual_mutual_bond e first second \<longleftrightarrow> expressed_consent e \<and> first \<and> second"

lemma identical_outward_words_can_support_one_external_judgment_while_hidden_assent_changes_the_truth_of_the_bond:
  "\<exists> e. judgment_from_consent_evidence e \<and> actual_mutual_bond e True True \<and> \<not> actual_mutual_bond e True False"
  by (rule exI[of _ "\<lparr>expressed_consent = True, evident_consent_fraud = False\<rparr>"])
     (simp add: judgment_from_consent_evidence_def actual_mutual_bond_def)

lemma lack_of_assent_can_preclude_the_actual_bond_while_fraud_remains_punishable_in_both_forums:
  fixes person :: "'e"
    and lacksAssent falseWords bound liableInPenance liableInCourt :: "'e \<Rightarrow> bool"
  assumes "lacksAssent person"
      "falseWords person"
      "(\<forall> x. lacksAssent x \<longrightarrow> \<not> bound x)"
      "(\<forall> x. falseWords x \<longrightarrow> liableInPenance x \<and> liableInCourt x)"
  shows "\<not> bound person \<and> liableInPenance person \<and> liableInCourt person"
  using assms by blast

lemma absence_of_one_persons_inward_assent_and_the_other_persons_reasonable_reliance_have_distinct_consequences:
  fixes caseAtIssue :: "'e"
    and bothAssent trueMarriage reasonableReliance manifestFraud innocentOfFault :: "'e \<Rightarrow> bool"
  assumes "\<not> bothAssent caseAtIssue"
      "(\<forall> x. trueMarriage x \<longrightarrow> bothAssent x)"
      "reasonableReliance caseAtIssue \<and> \<not> manifestFraud caseAtIssue"
      "(\<forall> x. reasonableReliance x \<longrightarrow> \<not> manifestFraud x \<longrightarrow> innocentOfFault x)"
  shows "\<not> trueMarriage caseAtIssue \<and> innocentOfFault caseAtIssue"
  using assms by blast

lemma a_correct_application_of_the_evidence_rule_can_be_mistaken_about_the_actual_first_union:
  fixes first :: "'e"
    and supportsPresumption externallyUpheld actualBond :: "'e \<Rightarrow> bool"
  assumes "supportsPresumption first"
      "(\<forall> x. supportsPresumption x \<longrightarrow> externallyUpheld x)"
      "\<not> actualBond first"
  shows "externallyUpheld first \<and> \<not> actualBond first"
  using assms by blast

lemma parental_permission_is_necessary_only_if_the_personal_power_needed_for_consent_is_held_by_the_parent:
  fixes daughter :: "'e"
    and independentlyDisposes fatherPermits trueMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> independentlyDisposes daughter"
      "\<not> fatherPermits daughter"
      "(\<forall> x. trueMarriage x \<longrightarrow> independentlyDisposes x \<or> fatherPermits x)"
  shows "\<not> trueMarriage daughter"
  using assms by blast

lemma the_analogy_with_penance_requires_priestly_intervention_in_marriage_only_if_the_relevant_immediate_effects_are_alike:
  fixes penance marriage :: "'e"
    and includesParticipantAct requiresPriest :: "'e \<Rightarrow> bool"
  assumes "includesParticipantAct penance \<and> includesParticipantAct marriage"
      "requiresPriest penance"
      "(\<forall> x y. includesParticipantAct x \<longrightarrow> includesParticipantAct y \<longrightarrow> requiresPriest x \<longrightarrow> requiresPriest y)"
  shows "requiresPriest marriage"
  using assms by blast

lemma the_baptismal_comparison_needs_the_permissibility_of_private_administration_to_track_validity_across_both_sacraments:
  fixes marriage :: "'e"
    and validInPrivate prohibitedInPrivate :: "'e \<Rightarrow> bool"
  assumes "prohibitedInPrivate marriage"
      "(\<forall> x. validInPrivate x \<longrightarrow> \<not> prohibitedInPrivate x)"
  shows "\<not> validInPrivate marriage"
  using assms by blast

lemma prohibition_of_two_cases_implies_equal_invalidity_only_if_the_prohibition_touches_the_same_constitutive_condition:
  fixes kinship clandestinity :: "'e"
    and prohibited invalid :: "'e \<Rightarrow> bool"
  assumes "prohibited kinship \<and> prohibited clandestinity"
      "invalid kinship"
      "(\<forall> x y. prohibited x \<longrightarrow> prohibited y \<longrightarrow> invalid x \<longrightarrow> invalid y)"
  shows "invalid clandestinity"
  using assms by blast

lemma an_efficient_cause_present_in_public_and_private_has_its_effect_in_both_cases_under_the_same_sufficiency_conditions:
  fixes publicAct privateAct :: "'e"
    and adequateConsent constitutes :: "'e \<Rightarrow> bool"
  assumes "adequateConsent publicAct \<and> adequateConsent privateAct"
      "(\<forall> x. adequateConsent x \<longrightarrow> constitutes x)"
  shows "constitutes publicAct \<and> constitutes privateAct"
  using assms by blast

lemma eligibility_and_present_words_supply_the_historical_material_and_formal_conditions_even_in_private:
  fixes privateAct :: "'e"
    and eligible presentExpression sacramental :: "'e \<Rightarrow> bool"
  assumes "eligible privateAct"
      "presentExpression privateAct"
      "(\<forall> x. eligible x \<longrightarrow> presentExpression x \<longrightarrow> sacramental x)"
  shows "sacramental privateAct"
  using assms by blast

lemma parental_authority_for_education_is_compatible_with_the_childs_retained_personal_power_to_consent:
  fixes daughter :: "'e"
    and subjectToEducation freePersonalPower canConsentWithoutFather :: "'e \<Rightarrow> bool"
  assumes "subjectToEducation daughter"
      "freePersonalPower daughter"
      "(\<forall> x. freePersonalPower x \<longrightarrow> canConsentWithoutFather x)"
  shows "subjectToEducation daughter \<and> canConsentWithoutFather daughter"
  using assms by blast

lemma sufficiency_for_the_immediate_nuptial_bond_is_compatible_with_insufficiency_for_penitential_absolution:
  fixes marriage penance :: "'e"
    and bond absolution :: "'f"
    and participantsSufficient :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "participantsSufficient marriage bond"
      "\<not> participantsSufficient penance absolution"
  shows "\<not> ((\<forall> x y a c. participantsSufficient x a \<longrightarrow> participantsSufficient y c))"
  using assms by blast

lemma an_emergency_exception_for_baptism_is_compatible_with_a_different_ordinary_rule_for_marriage:
  fixes baptism marriage :: "'e"
    and sacramentOfNecessity emergencyException clandestinityProhibited :: "'e \<Rightarrow> bool"
  assumes "sacramentOfNecessity baptism \<and> \<not> sacramentOfNecessity marriage"
      "(\<forall> x. sacramentOfNecessity x \<longrightarrow> emergencyException x)"
      "clandestinityProhibited marriage"
  shows "emergencyException baptism \<and> \<not> sacramentOfNecessity marriage \<and> clandestinityProhibited marriage"
  using assms by blast

lemma a_valid_historical_private_union_and_an_ineligible_union_can_both_be_prohibited_for_different_reasons:
  fixes privateAct ineligibleAct :: "'e"
    and prohibited eligible valid :: "'e \<Rightarrow> bool"
  assumes "prohibited privateAct \<and> prohibited ineligibleAct"
      "valid privateAct"
      "\<not> eligible ineligibleAct"
      "(\<forall> x. valid x \<longrightarrow> eligible x)"
  shows "((\<exists> x. prohibited x \<and> valid x)) \<and> ((\<exists> x. prohibited x \<and> \<not> valid x))"
  using assms by blast

end
