theory Betrothal_Mutual_Consent_And_The_Education_Of_The_Child
  imports Conditional_Purpose_The_Marian_Vow_And_The_Good_Offered
begin

lemma ordering_marriage_to_an_act_makes_betrothal_incompatible_with_its_renunciation_only_under_a_rule_of_intention:
  fixes betrothed intendsUse :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "\<not> intendsUse mary"
    "\<forall> p. betrothed p \<longrightarrow> intendsUse p"
  shows "\<not> betrothed mary"
  using assms by blast

lemma submission_to_a_divine_disposition_does_not_make_betrothal_evidence_of_an_intention_to_use_the_marriage:
  fixes mary :: "'p"
    and purpose submits desiresUnion instruction complies betrothed :: "'p \<Rightarrow> bool"
  assumes "purpose mary"
    "submits mary"
    "\<forall> p. submits p \<longrightarrow> instruction p \<longrightarrow> complies p"
    "\<not> desiresUnion mary"
    "betrothed mary"
  shows "(betrothed mary \<and> purpose mary \<and> (instruction mary \<longrightarrow> complies mary)) \<and> \<not> (\<forall> p. betrothed p \<longrightarrow> desiresUnion p)"
proof -
  have prior: "(purpose mary \<and> (instruction mary \<longrightarrow> complies mary)) \<and> \<not> (\<forall>p. submits p \<longrightarrow> desiresUnion p)"
    by (rule the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity[where mary=mary and willsVirginity=purpose and acceptsDivineDisposition=submits and desiresIntercourse=desiresUnion and divineInstruction=instruction and complies=complies, OF assms(1-4)])
  from prior assms(4,5) show ?thesis by blast
qed

lemma an_argument_from_the_publicity_of_confirming_miracles_depends_on_classifying_this_birth_as_a_public_confirmation:
  fixes confirms shouldBeManifest fittinglyVeiled :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "confirms birth"
    "\<forall> e. confirms e \<longrightarrow> shouldBeManifest e"
    "\<forall> e. shouldBeManifest e \<longrightarrow> \<not> fittinglyVeiled e"
  shows "\<not> fittinglyVeiled birth"
  using assms by blast

lemma an_event_proposed_as_an_object_of_faith_need_not_have_the_publicity_required_of_a_sign_confirming_faith:
  fixes objectOfFaith confirms publiclyManifest :: "'e \<Rightarrow> bool"
    and birth sign :: "'e"
  assumes "objectOfFaith birth \<and> \<not> publiclyManifest birth"
    "confirms sign"
    "\<forall> e. confirms e \<longrightarrow> publiclyManifest e"
  shows "publiclyManifest sign \<and> \<not> (\<forall> e. objectOfFaith e \<longrightarrow> publiclyManifest e)"
  using assms by blast

lemma the_confession_reported_in_mark_establishes_later_recognition_but_requires_another_premise_to_date_it_to_infancy:
  fixes recognizes :: "'t \<Rightarrow> bool"
    and infancy later :: "'t"
  assumes "recognizes later"
    "recognizes later \<longrightarrow> recognizes infancy"
  shows "recognizes infancy"
  using assms by blast

lemma a_capacity_for_perception_and_later_recognition_can_coexist_with_an_earlier_limit_on_knowledge:
  fixes capacity limited recognizes :: "'t \<Rightarrow> bool"
    and infancy later :: "'t"
  assumes "capacity infancy"
    "limited infancy"
    "\<forall> t. limited t \<longrightarrow> \<not> recognizes t"
    "recognizes later"
  shows "(capacity infancy \<and> \<not> recognizes infancy) \<and> recognizes later"
  using assms by blast

lemma the_objection_to_jeromes_reason_assumes_the_historical_charge_was_possible_only_against_a_married_or_betrothed_woman:
  fixes espoused liableToCharge :: "'p \<Rightarrow> bool"
    and woman :: "'p"
  assumes "\<not> espoused woman"
    "\<forall> p. liableToCharge p \<longrightarrow> espoused p"
  shows "\<not> liableToCharge woman"
  using assms by blast

lemma a_distinct_status_addressed_by_deuteronomy_undercuts_the_exclusive_premise_of_the_legal_objection:
  fixes inHouse espoused coveredByText :: "'p \<Rightarrow> bool"
    and instanceAtIssue :: "'p"
  assumes "inHouse instanceAtIssue \<and> \<not> espoused instanceAtIssue"
    "\<forall> p. inHouse p \<longrightarrow> coveredByText p"
  shows "coveredByText instanceAtIssue \<and> \<not> (\<forall> p. coveredByText p \<longrightarrow> espoused p)"
  using assms by blast

lemma luke_and_matthew_refer_the_espousal_to_the_same_mother_in_their_accounts_of_the_annunciation_and_birth:
  fixes betrothed virgin :: "'p \<Rightarrow> bool"
    and matthewsMary lukesMary :: "'p"
  assumes "betrothed matthewsMary"
    "virgin lukesMary"
    "matthewsMary = lukesMary"
  shows "\<exists> p. betrothed p \<and> virgin p"
  using assms by auto

lemma jeromes_preference_for_the_term_guardian_excludes_marriage_only_if_it_absorbs_every_sense_of_husband:
  fixes guardian husband married :: "'p \<Rightarrow> bool"
    and joseph :: "'p"
  assumes "guardian joseph"
    "\<forall> p. guardian p \<longrightarrow> \<not> husband p"
    "\<forall> p. married p \<longrightarrow> husband p"
  shows "\<not> married joseph"
  using assms by blast

lemma jesus_guardian_can_be_marys_husband_by_the_form_of_marriage_while_lacking_its_bodily_exercise:
  fixes union :: "'u"
    and consent bond bodily guardian :: "'u \<Rightarrow> bool"
  assumes "consent union"
    "\<forall> u. consent u \<longrightarrow> bond u"
    "\<not> bodily union"
    "guardian union"
  shows "(guardian union \<and> bond union) \<and> \<not> bodily union"
proof -
  have prior: "bond union \<and> \<not> bodily union" by (rule a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise[where marriage=union and joinedInConsent=consent and trueBond=bond and consummated=bodily, OF assms(1-3)])
  from prior assms(4) show ?thesis by blast
qed

lemma the_supposed_incompatibility_of_betrothal_and_real_marriage_requires_nuptials_to_mean_an_indispensable_further_event:
  fixes nuptials trueMarriage :: "'u \<Rightarrow> bool"
    and household :: "'u"
  assumes "\<not> nuptials household"
    "\<forall> u. trueMarriage u \<longrightarrow> nuptials u"
  shows "\<not> trueMarriage household"
  using assms by blast

lemma reading_jeromes_nuptials_as_bodily_union_preserves_the_true_bond_while_denying_the_act:
  fixes family :: "'u"
    and consent bond bodily nuptialsHere :: "'u \<Rightarrow> bool"
  assumes "consent family"
    "\<forall> u. consent u \<longrightarrow> bond u"
    "\<not> bodily family"
    "\<forall> u. nuptialsHere u \<longrightarrow> bodily u"
  shows "bond family \<and> \<not> nuptialsHere family"
proof -
  have prior: "bond family \<and> \<not> bodily family" by (rule a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise[where marriage=family and joinedInConsent=consent and trueBond=bond and consummated=bodily, OF assms(1-3)])
  from prior assms(4) show ?thesis by blast
qed

lemma remigiuss_reading_requires_a_further_step_from_the_absence_of_a_celebration_to_absence_of_a_marriage:
  fixes ceremony bond :: "'u \<Rightarrow> bool"
    and family :: "'u"
  assumes "\<not> ceremony family"
    "\<forall> u. bond u \<longrightarrow> ceremony u"
  shows "\<not> bond family"
  using assms by blast

lemma chrysostoms_reading_separates_living_in_the_house_and_first_troth_from_the_later_solemn_celebration:
  fixes atHome troth title solemn :: "'u \<Rightarrow> bool"
    and family :: "'u"
  assumes "atHome family \<and> troth family"
    "\<forall> u. troth u \<longrightarrow> title u"
    "\<not> solemn family"
  shows "(atHome family \<and> title family) \<and> \<not> (\<forall> u. atHome u \<longrightarrow> title u \<longrightarrow> solemn u)"
  using assms by blast

lemma augustines_counterexample_to_compulsory_consummation_exhibits_mutual_continence_with_a_real_bond:
  fixes agreedContinence married bodily :: "'u \<Rightarrow> bool"
    and family :: "'u"
  assumes "agreedContinence family \<and> married family"
    "\<forall> u. agreedContinence u \<longrightarrow> \<not> bodily u"
  shows "married family \<and> \<not> (\<forall> u. married u \<longrightarrow> bodily u)"
  using assms by blast

lemma the_three_nuptial_goods_and_the_work_of_raising_the_child_do_not_require_the_spouses_to_have_begotten_him_together:
  fixes family :: "'u"
    and offspring fidelity bond bodily raising servesEnd :: "'u \<Rightarrow> bool"
  assumes "offspring family"
    "fidelity family"
    "bond family"
    "\<not> bodily family"
    "raising family"
    "\<forall> u. raising u \<longrightarrow> servesEnd u"
  shows "(servesEnd family \<and> \<not> bodily family) \<and> \<not> (\<forall> u. offspring u \<longrightarrow> fidelity u \<longrightarrow> bond u \<longrightarrow> bodily u)"
proof -
  have counter: "\<not> (\<forall>u. offspring u \<longrightarrow> fidelity u \<longrightarrow> bond u \<longrightarrow> bodily u)"
    by (rule the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case[where holyFamily=family and offspring=offspring and fidelity=fidelity and bond=bond and bodily=bodily, OF assms(1-4)])
  from counter assms(4-6) show ?thesis by blast
qed

end
