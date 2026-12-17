theory Aquinas_SupplementBond
  imports Aquinas_SupplementKinship
begin

lemma a_counterinstance_defeats_the_judgment_of_permanent_incapacity:
  fixes person :: "'e"
    and occasion :: "'f"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "performs person occasion"
  shows "\<not> ((\<forall> t. \<not> performs person t))"
  using assms by blast

lemma an_incapacity_relative_to_one_partner_does_not_establish_universal_incapacity:
  fixes first second :: "'e"
    and ableWith :: "'e \<Rightarrow> bool"
  assumes "\<not> ableWith first"
      "ableWith second"
  shows "\<not> ableWith first \<and> \<not> ((\<forall> x. \<not> ableWith x))"
  using assms by blast

lemma capacity_at_the_time_of_assent_matters_for_the_act_of_consent:
  fixes lucid impaired :: "'e"
    and hasReason presentlyAssents validConsent :: "'e \<Rightarrow> bool"
  assumes "hasReason lucid"
      "presentlyAssents lucid"
      "\<not> hasReason impaired"
      "(\<forall> x. hasReason x \<longrightarrow> presentlyAssents x \<longrightarrow> validConsent x)"
      "(\<forall> x. validConsent x \<longrightarrow> hasReason x)"
  shows "validConsent lucid \<and> \<not> validConsent impaired"
  using assms by blast

lemma a_penal_prohibition_can_leave_a_subsequent_bond_valid:
  fixes pair :: "'e"
    and imposedProhibition constitutiveConsent valid prohibited :: "'e \<Rightarrow> bool"
  assumes "imposedProhibition pair"
      "constitutiveConsent pair"
      "(\<forall> x. imposedProhibition x \<longrightarrow> prohibited x)"
      "(\<forall> x. constitutiveConsent x \<longrightarrow> valid x)"
  shows "prohibited pair \<and> valid pair"
  using assms by blast

lemma a_legal_age_presumption_and_an_individual_capacity_test_can_diverge:
  fixes person :: "'e"
    and belowThreshold lacksCapacity :: "'e \<Rightarrow> bool"
  assumes "belowThreshold person"
      "\<not> lacksCapacity person"
  shows "\<not> ((\<forall> x. belowThreshold x \<longrightarrow> lacksCapacity x))"
  using assms by blast

lemma contrary_educational_intentions_defeat_a_postulate_of_common_intent:
  fixes family :: "'e"
    and contraryEnds commonAim suitableByThisTest :: "'e \<Rightarrow> bool"
  assumes "contraryEnds family"
      "(\<forall> x. contraryEnds x \<longrightarrow> \<not> commonAim x)"
      "(\<forall> x. suitableByThisTest x \<longrightarrow> commonAim x)"
  shows "\<not> suitableByThisTest family"
  using assms by blast

lemma natural_marriage_can_be_recognized_without_the_final_sacramental_perfection:
  fixes union :: "'e"
    and naturalOffice marriage finalPerfection :: "'e \<Rightarrow> bool"
  assumes "naturalOffice union"
      "(\<forall> x. naturalOffice x \<longrightarrow> marriage x)"
      "\<not> finalPerfection union"
  shows "marriage union \<and> \<not> finalPerfection union"
  using assms by blast

lemma remaining_with_a_spouse_can_be_good_without_being_obligatory:
  fixes union :: "'e"
    and hopeOfConversion mayRemain mustRemain :: "'e \<Rightarrow> bool"
  assumes "hopeOfConversion union"
      "(\<forall> x. hopeOfConversion x \<longrightarrow> mayRemain x)"
      "\<not> mustRemain union"
  shows "mayRemain union \<and> \<not> mustRemain union"
  using assms by blast

lemma release_from_a_former_obligation_leaves_room_for_free_continuance:
  fixes convert :: "'e"
    and priorLifeEnded formerDuty stillObliged mayContinue :: "'e \<Rightarrow> bool"
  assumes "priorLifeEnded convert"
      "formerDuty convert"
      "(\<forall> x. priorLifeEnded x \<longrightarrow> formerDuty x \<longrightarrow> \<not> stillObliged x)"
      "mayContinue convert"
  shows "\<not> stillObliged convert \<and> mayContinue convert"
  using assms by blast

lemma the_disposition_of_the_departing_partner_changes_the_remarriage_case:
  fixes peaceful hostile :: "'e"
    and peacefulOffer urgesApostasy mayRemarry :: "'e \<Rightarrow> bool"
  assumes "peacefulOffer peaceful"
      "urgesApostasy hostile"
      "(\<forall> x. peacefulOffer x \<longrightarrow> \<not> mayRemarry x)"
      "(\<forall> x. urgesApostasy x \<longrightarrow> mayRemarry x)"
  shows "\<not> mayRemarry peaceful \<and> mayRemarry hostile"
  using assms by blast

lemma an_offense_generally_does_not_suffice_for_the_specified_separation:
  fixes offense :: "'e"
    and againstFidelity againstFaith qualifiesForSeparation :: "'e \<Rightarrow> bool"
  assumes "\<not> againstFidelity offense"
      "\<not> againstFaith offense"
      "(\<forall> x. qualifiesForSeparation x \<longrightarrow> againstFidelity x \<or> againstFaith x)"
  shows "\<not> qualifiesForSeparation offense"
  using assms by blast

lemma secular_immunity_does_not_entail_private_authority_to_kill:
  fixes act :: "'e"
    and civilImmunity privateKilling licit :: "'e \<Rightarrow> bool"
  assumes "civilImmunity act"
      "privateKilling act"
      "(\<forall> x. privateKilling x \<longrightarrow> \<not> licit x)"
  shows "civilImmunity act \<and> \<not> licit act"
  using assms by blast

lemma an_impediment_relative_to_a_particular_partner_need_not_be_universal:
  fixes intended other :: "'e"
    and ineligibleWith :: "'e \<Rightarrow> bool"
  assumes "ineligibleWith intended"
      "\<not> ineligibleWith other"
  shows "ineligibleWith intended \<and> \<not> ((\<forall> x. ineligibleWith x))"
  using assms by blast

lemma one_cannot_offer_by_vow_what_is_already_due_to_another:
  fixes renunciation :: "'e"
    and infringesPriorClaim freeToOffer validUnilateralVow :: "'e \<Rightarrow> bool"
  assumes "infringesPriorClaim renunciation"
      "(\<forall> x. infringesPriorClaim x \<longrightarrow> \<not> freeToOffer x)"
      "(\<forall> x. validUnilateralVow x \<longrightarrow> freeToOffer x)"
  shows "\<not> validUnilateralVow renunciation"
  using assms by blast

lemma the_spiritual_death_analogy_has_a_condition_of_nonconsummation:
  fixes union :: "'e"
    and spiritualBondOnly entersReligion released :: "'e \<Rightarrow> bool"
  assumes "spiritualBondOnly union"
      "entersReligion union"
      "(\<forall> x. spiritualBondOnly x \<longrightarrow> entersReligion x \<longrightarrow> released x)"
  shows "released union"
  using assms by blast

lemma the_permission_after_profession_uses_the_prior_release:
  fixes remainingSpouse :: "'e"
    and otherProfessedBeforeConsummation freeOfPriorBond mayWed :: "'e \<Rightarrow> bool"
  assumes "otherProfessedBeforeConsummation remainingSpouse"
      "(\<forall> x. otherProfessedBeforeConsummation x \<longrightarrow> freeOfPriorBond x)"
      "(\<forall> x. freeOfPriorBond x \<longrightarrow> mayWed x)"
  shows "mayWed remainingSpouse"
  using assms by blast

lemma the_innocence_of_an_injured_spouse_cannot_be_assumed_in_every_case:
  fixes spouse :: "'e"
    and equallyCulpable innocentParty mayInvokePrivilege :: "'e \<Rightarrow> bool"
  assumes "equallyCulpable spouse"
      "(\<forall> x. equallyCulpable x \<longrightarrow> \<not> innocentParty x)"
      "(\<forall> x. mayInvokePrivilege x \<longrightarrow> innocentParty x)"
  shows "\<not> mayInvokePrivilege spouse"
  using assms by blast

lemma prior_amendment_ends_the_need_for_a_corrective_penalty:
  fixes spouse :: "'e"
    and amended requiresCorrection mustSeparateToCorrect :: "'e \<Rightarrow> bool"
  assumes "amended spouse"
      "(\<forall> x. amended x \<longrightarrow> \<not> requiresCorrection x)"
      "(\<forall> x. mustSeparateToCorrect x \<longrightarrow> requiresCorrection x)"
  shows "\<not> mustSeparateToCorrect spouse"
  using assms by blast

lemma public_separation_requires_the_judgment_of_the_competent_court:
  fixes separation :: "'e"
    and judiciallyAuthorized permanentPublicSeparation privateWithdrawal :: "'e \<Rightarrow> bool"
  assumes "\<not> judiciallyAuthorized separation"
      "(\<forall> x. permanentPublicSeparation x \<longrightarrow> judiciallyAuthorized x)"
      "privateWithdrawal separation"
  shows "privateWithdrawal separation \<and> \<not> permanentPublicSeparation separation"
  using assms by blast

lemma the_same_sufficient_ground_can_apply_to_both_spouses:
  fixes husband wife :: "'e"
    and brokeFaith sufficientGround :: "'e \<Rightarrow> bool"
  assumes "brokeFaith husband"
      "brokeFaith wife"
      "(\<forall> x. brokeFaith x \<longrightarrow> sufficientGround x)"
  shows "sufficientGround husband \<and> sufficientGround wife"
  using assms by blast

lemma continuing_marriage_excludes_a_new_union_despite_separation:
  fixes pair :: "'e"
    and separated livingBond freeForNewUnion :: "'e \<Rightarrow> bool"
  assumes "separated pair"
      "livingBond pair"
      "(\<forall> x. livingBond x \<longrightarrow> \<not> freeForNewUnion x)"
  shows "separated pair \<and> \<not> freeForNewUnion pair"
  using assms by blast

lemma amendment_changes_the_corrective_reason_for_refusing_reconciliation:
  fixes first second :: "'e"
    and amended persistsInFault mayReconcile :: "'e \<Rightarrow> bool"
  assumes "amended first"
      "persistsInFault second"
      "(\<forall> x. amended x \<longrightarrow> mayReconcile x)"
      "(\<forall> x. persistsInFault x \<longrightarrow> \<not> mayReconcile x)"
  shows "mayReconcile first \<and> \<not> mayReconcile second"
  using assms by blast

lemma death_terminates_the_specific_obstacle_from_a_previous_marriage:
  fixes survivor :: "'e"
    and spouseDied formerBondStillBinds barredByFormerBond :: "'e \<Rightarrow> bool"
  assumes "spouseDied survivor"
      "(\<forall> x. spouseDied x \<longrightarrow> \<not> formerBondStillBinds x)"
      "(\<forall> x. barredByFormerBond x \<longrightarrow> formerBondStillBinds x)"
  shows "\<not> barredByFormerBond survivor"
  using assms by blast

lemma the_same_matter_and_form_criterion_applies_to_a_subsequent_marriage:
  fixes subsequent :: "'e"
    and eligiblePersons presentAssent sacrament :: "'e \<Rightarrow> bool"
  assumes "eligiblePersons subsequent"
      "presentAssent subsequent"
      "(\<forall> x. eligiblePersons x \<longrightarrow> presentAssent x \<longrightarrow> sacrament x)"
  shows "sacrament subsequent"
  using assms by blast

end
