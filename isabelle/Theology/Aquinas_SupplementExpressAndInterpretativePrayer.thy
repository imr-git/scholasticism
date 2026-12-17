theory Aquinas_SupplementExpressAndInterpretativePrayer
  imports Aquinas_SupplementKnowledgeAndIntercession
begin

lemma delay_until_the_company_is_complete_does_not_imply_final_refusal_of_the_martyrs_petition:
  fixes petition fulfillment :: "nat"
  assumes "petition < fulfillment"
  shows "petition \<noteq> fulfillment \<and> petition \<le> fulfillment"
  using assms by auto

lemma a_conditional_denial_concerning_moses_and_samuel_in_their_earthly_state_does_not_cover_every_glorified_petition:
  fixes earthly glorified :: "'e"
    and petitionGranted :: "'e \<Rightarrow> bool"
  assumes "\<not> petitionGranted earthly \<and> petitionGranted glorified"
  shows "earthly \<noteq> glorified"
  using assms by auto

lemma opposed_national_claims_submitted_for_judgment_need_not_be_opposed_personal_petitions_of_the_angels:
  fixes first second :: "'e"
    and opposedClaims conflictingWills :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "opposedClaims first second \<and> \<not> conflictingWills first second"
  shows "\<not> ((\<forall> x y. opposedClaims x y \<longrightarrow> conflictingWills x y))"
  using assms by blast

lemma the_end_of_meriting_for_oneself_excludes_successful_petition_only_if_every_grant_is_personally_merited:
  fixes grant :: "'e"
    and requestedObtained earnedPersonally :: "'e \<Rightarrow> bool"
  assumes "requestedObtained grant \<and> \<not> earnedPersonally grant"
  shows "\<not> ((\<forall> x. requestedObtained x \<longrightarrow> earnedPersonally x))"
  using assms by blast

lemma a_predetermined_end_can_include_a_determined_means_without_that_means_becoming_superfluous:
  fixes petition result :: "'e"
    and ordained :: "'e \<Rightarrow> bool"
    and meansTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "ordained result \<and> ordained petition \<and> meansTo petition result"
  shows "(\<exists> m. ordained m \<and> meansTo m result)"
  using assms by blast

lemma a_petition_for_relief_does_not_itself_pay_off_the_uncompleted_satisfaction_regardless_of_the_worth_of_the_petitioner:
  fixes saint :: "'e"
    and petitions performsSatisfaction :: "'e \<Rightarrow> bool"
  assumes "petitions saint \<and> \<not> performsSatisfaction saint"
  shows "\<not> ((\<forall> p. petitions p \<longrightarrow> performsSatisfaction p))"
  using assms by blast

lemma the_narrative_of_jeremiah_and_judas_furnishes_a_case_of_heard_intercession_under_the_contrarys_reading:
  fixes jeremiah :: "'e"
    and intercedes prayerHeard :: "'e \<Rightarrow> bool"
  assumes "intercedes jeremiah \<and> prayerHeard jeremiah"
  shows "(\<exists> s. intercedes s \<and> prayerHeard s)"
  using assms by blast

lemma jeromes_a_fortiori_argument_preserves_the_ability_to_intercede_across_the_saints_transition_to_glory:
  fixes before after :: "'e"
    and canIntercede :: "'e \<Rightarrow> bool"
  assumes "canIntercede before"
      "canIntercede before \<longrightarrow> canIntercede after"
  shows "canIntercede after"
  using assms by blast

lemma the_churchs_recurring_request_for_the_saints_help_exhibits_reliance_on_intercession:
  fixes rite :: "'e"
    and requestsSaints expectsIntercession :: "'e \<Rightarrow> bool"
  assumes "requestsSaints rite"
      "(\<forall> r. requestsSaints r \<longrightarrow> expectsIntercession r)"
  shows "expectsIntercession rite"
  using assms by blast

lemma an_express_petition_conformed_to_gods_unqualified_will_is_granted_while_merit_can_fail_to_benefit_an_undisposed_recipient:
  fixes petition person :: "'e"
    and requested unqualifiedDivineWill fulfilled disposed benefitsFromMerit :: "'e \<Rightarrow> bool"
  assumes "requested petition"
      "(\<forall> p. requested p \<longrightarrow> unqualifiedDivineWill p)"
      "(\<forall> p. unqualifiedDivineWill p \<longrightarrow> fulfilled p)"
      "(\<forall> p. benefitsFromMerit p \<longrightarrow> disposed p)"
      "\<not> disposed person"
  shows "fulfilled petition \<and> \<not> benefitsFromMerit person"
  using assms by blast

lemma a_desire_for_fullness_can_coexist_with_consent_to_wait_until_its_appointed_occasion:
  fixes martyr :: "'e"
    and desiresFullness consentsToTiming demandsImmediate :: "'e \<Rightarrow> bool"
  assumes "desiresFullness martyr \<and> consentsToTiming martyr"
      "(\<forall> p. consentsToTiming p \<longrightarrow> \<not> demandsImmediate p)"
  shows "desiresFullness martyr \<and> \<not> demandsImmediate martyr"
  using assms by blast

lemma a_scriptural_counterfactual_about_petitioners_in_life_has_a_narrower_domain_than_one_about_every_prayer_in_glory:
  fixes earthlyCase glorifiedCase :: "'e"
    and underJeremiahCondition :: "'e \<Rightarrow> bool"
  assumes "underJeremiahCondition earthlyCase \<and> \<not> underJeremiahCondition glorifiedCase"
  shows "earthlyCase \<noteq> glorifiedCase"
  using assms by auto

lemma two_angels_can_report_opposing_evidence_while_consenting_to_one_judgment_of_the_same_authority:
  fixes angelOne angelTwo claimOne claimTwo verdict :: "'e"
    and reports consents :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "reports angelOne claimOne \<and> reports angelTwo claimTwo"
      "consents angelOne verdict \<and> consents angelTwo verdict"
  shows "(reports angelOne claimOne \<and> reports angelTwo claimTwo) \<and> ((\<exists> v. consents angelOne v \<and> consents angelTwo v))"
  using assms by blast

lemma receiving_through_liberality_is_compatible_with_the_absence_of_a_new_personal_merit:
  fixes benefit :: "'e"
    and obtainedByPetition newlyMerited :: "'e \<Rightarrow> bool"
  assumes "obtainedByPetition benefit \<and> \<not> newlyMerited benefit"
  shows "\<not> ((\<forall> x. obtainedByPetition x \<longrightarrow> newlyMerited x))"
  using assms by blast

lemma ordaining_a_petition_as_a_means_and_ordaining_its_end_can_belong_to_one_plan:
  fixes plan prayer goal :: "'e"
    and includesMeans includesEnd :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and advances :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "includesMeans plan prayer \<and> includesEnd plan goal"
      "advances prayer goal"
  shows "(\<exists> m. includesMeans plan m \<and> advances m goal \<and> includesEnd plan goal)"
  using assms by blast

lemma the_livings_substitutionary_satisfaction_and_the_saints_intercession_have_distinct_conditions_of_exercise:
  fixes living saint :: "'e"
    and canSatisfy petitions :: "'e \<Rightarrow> bool"
  assumes "canSatisfy living"
      "petitions saint \<and> \<not> canSatisfy saint"
  shows "living \<noteq> saint \<and> petitions saint"
  using assms by auto

end
