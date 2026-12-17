theory Aquinas_SupplementOrdersAndPriorMarriage
  imports Aquinas_SupplementPriorVowsAndConsent
begin

lemma shared_sacramental_status_removes_an_impediment_only_under_the_assumption_that_all_opposition_is_between_the_sacraments_as_such:
  fixes orders marriage :: "'e"
    and sacrament :: "'e \<Rightarrow> bool"
    and essentiallyOpposed impedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sacrament orders \<and> sacrament marriage"
      "(\<forall> x y. sacrament x \<longrightarrow> sacrament y \<longrightarrow> \<not> essentiallyOpposed x y)"
      "(\<forall> x y. impedes x y \<longrightarrow> essentiallyOpposed x y)"
  shows "\<not> impedes orders marriage"
  using assms by blast

lemma an_eastern_example_can_be_transferred_only_if_both_the_practice_report_and_the_uniformity_of_discipline_are_granted:
  fixes east west :: "'e"
    and barsNewMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> barsNewMarriage east"
      "barsNewMarriage west \<longrightarrow> barsNewMarriage east"
  shows "\<not> barsNewMarriage west"
  using assms by blast

lemma the_signification_of_marriage_creates_a_positive_obligation_for_ministers_only_with_a_further_premise_about_signs:
  fixes minister :: "'e"
    and representsChrist shouldUseMaritalSign :: "'e \<Rightarrow> bool"
  assumes "representsChrist minister"
      "(\<forall> x. representsChrist x \<longrightarrow> shouldUseMaritalSign x)"
  shows "shouldUseMaritalSign minister"
  using assms by blast

lemma shared_spiritual_purpose_would_bar_all_orders_from_marriage_only_if_purpose_were_the_entire_ground:
  fixes minor sacred :: "'e"
    and spiritual barsMarriage :: "'e \<Rightarrow> bool"
  assumes "spiritual minor \<and> spiritual sacred"
      "\<not> barsMarriage minor"
      "(\<forall> x y. spiritual x \<longrightarrow> spiritual y \<longrightarrow> barsMarriage x \<longrightarrow> barsMarriage y)"
  shows "\<not> barsMarriage sacred"
  using assms by blast

lemma common_eligibility_for_clerical_privileges_cannot_be_an_exhaustive_ground_of_a_bar_absent_in_minor_orders:
  fixes minor sacred :: "'e"
    and eligibleForBenefits barsMarriage :: "'e \<Rightarrow> bool"
  assumes "eligibleForBenefits minor \<and> eligibleForBenefits sacred"
      "\<not> barsMarriage minor"
      "(\<forall> x y. eligibleForBenefits x \<longrightarrow> eligibleForBenefits y \<longrightarrow> barsMarriage x \<longrightarrow> barsMarriage y)"
  shows "\<not> barsMarriage sacred"
  using assms by blast

lemma the_decretals_command_of_separation_implies_invalidity_under_the_premise_protecting_a_valid_marriage:
  fixes attemptedMarriage :: "'e"
    and separationRequired valid :: "'e \<Rightarrow> bool"
  assumes "separationRequired attemptedMarriage"
      "(\<forall> x. valid x \<longrightarrow> \<not> separationRequired x)"
  shows "\<not> valid attemptedMarriage"
  using assms by blast

lemma an_attached_continence_vow_yields_a_marriage_prohibition_for_the_orders_to_which_it_is_attached:
  fixes grade :: "'e"
    and attachedVow barsMarriage :: "'e \<Rightarrow> bool"
  assumes "attachedVow grade"
      "(\<forall> x. attachedVow x \<longrightarrow> barsMarriage x)"
  shows "(\<exists> x. attachedVow x \<and> barsMarriage x)"
  using assms by blast

datatype marriage_discipline = EasternDiscipline | WesternDiscipline
datatype marriage_question_after_orders = NewContract | EarlierSpousesClaim bool
fun author_allows_after_orders :: "marriage_discipline \<Rightarrow> marriage_question_after_orders \<Rightarrow> bool" where
  "author_allows_after_orders place NewContract = False" |
  "author_allows_after_orders EasternDiscipline (EarlierSpousesClaim wifeConsented) = True" |
  "author_allows_after_orders WesternDiscipline (EarlierSpousesClaim wifeConsented) = (\<not> wifeConsented)"
lemma the_eastern_and_western_disciplines_in_the_text_differ_in_the_ordinary_use_of_an_earlier_marriage:
  "(\<forall>place. \<not> author_allows_after_orders place NewContract) \<and>
    author_allows_after_orders EasternDiscipline (EarlierSpousesClaim True) \<and>
    \<not> author_allows_after_orders WesternDiscipline (EarlierSpousesClaim True) \<and>
    author_allows_after_orders WesternDiscipline (EarlierSpousesClaim False)"
  by simp

lemma a_practical_conflict_of_acts_does_not_imply_opposition_of_the_two_sacraments_as_such:
  fixes orders matrimony :: "'e"
    and actsConflict opposedAsSacraments :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actsConflict orders matrimony"
      "\<not> opposedAsSacraments orders matrimony"
  shows "\<not> ((\<forall> x y. actsConflict x y \<longrightarrow> opposedAsSacraments x y))"
  using assms by blast

lemma the_historical_rule_against_a_new_contract_is_shared_despite_a_difference_in_whether_an_attached_vow_is_presumed:
  fixes eastern western :: "'e"
    and barsNewContract attachedVow :: "'e \<Rightarrow> bool"
  assumes "barsNewContract eastern \<and> barsNewContract western"
      "\<not> attachedVow eastern \<and> attachedVow western"
  shows "((\<exists> x. barsNewContract x \<and> \<not> attachedVow x)) \<and> ((\<exists> x. barsNewContract x \<and> attachedVow x))"
  using assms by blast

lemma the_existence_of_a_higher_ranking_ministerial_sign_blocks_the_claim_that_marriage_is_the_only_available_sign:
  fixes ministry marriage :: "'e"
    and signifiesChrist :: "'e \<Rightarrow> bool"
    and dignity :: "'e \<Rightarrow> nat"
  assumes "signifiesChrist ministry"
      "dignity marriage < dignity ministry"
  shows "(\<exists> x. signifiesChrist x \<and> x \<noteq> marriage)"
  using assms by fastforce

lemma loss_of_the_exercise_of_a_minor_order_can_remove_the_associated_benefice_and_privilege_without_prohibiting_contracting_marriage:
  fixes marriedCleric :: "'e"
    and mayMarry mayExercise receivesBenefice retainsPrivilege :: "'e \<Rightarrow> bool"
  assumes "mayMarry marriedCleric"
      "\<not> mayExercise marriedCleric"
      "(\<forall> x. receivesBenefice x \<longrightarrow> mayExercise x)"
      "(\<forall> x. retainsPrivilege x \<longrightarrow> mayExercise x)"
  shows "mayMarry marriedCleric \<and> \<not> receivesBenefice marriedCleric \<and> \<not> retainsPrivilege marriedCleric"
  using assms by blast

lemma the_wifes_right_would_be_prejudiced_only_if_a_stronger_spiritual_bond_extinguished_her_side_of_an_earlier_obligation:
  fixes wife :: "'e"
    and existingClaim receivesPrejudice :: "'e \<Rightarrow> bool"
    and canRequire :: "'e \<Rightarrow> bool"
  assumes "existingClaim wife"
      "\<not> canRequire wife"
      "(\<forall> x. existingClaim x \<longrightarrow> \<not> canRequire x \<longrightarrow> receivesPrejudice x)"
  shows "receivesPrejudice wife"
  using assms by blast

lemma exclusive_marriage_and_a_vow_imposed_on_both_without_consent_would_find_the_wife_with_no_permitted_alternative:
  fixes wife :: "'e"
    and canRemarry canExerciseEarlierRight :: "'e \<Rightarrow> bool"
  assumes "\<not> canRemarry wife"
      "\<not> canExerciseEarlierRight wife"
  shows "\<not> (canRemarry wife \<or> canExerciseEarlierRight wife)"
  using assms by blast

lemma a_temporary_period_of_ministry_requiring_abstinence_can_present_the_same_issue_of_spousal_consent_as_time_reserved_for_prayer:
  fixes prayer ministry :: "'e"
    and requiresTemporaryAbstention needsConsent :: "'e \<Rightarrow> bool"
  assumes "requiresTemporaryAbstention prayer \<and> needsConsent prayer"
      "requiresTemporaryAbstention ministry"
      "(\<forall> x y. requiresTemporaryAbstention x \<longrightarrow> needsConsent x \<longrightarrow> requiresTemporaryAbstention y \<longrightarrow> needsConsent y)"
  shows "needsConsent ministry"
  using assms by blast

lemma symmetry_of_remarriage_restrictions_would_make_a_husbands_ordination_bind_his_surviving_wife:
  fixes priest widow :: "'e"
    and barredFromNewMarriage :: "'e \<Rightarrow> bool"
  assumes "barredFromNewMarriage priest"
      "\<not> barredFromNewMarriage widow"
  shows "\<not> (barredFromNewMarriage priest \<longrightarrow> barredFromNewMarriage widow)"
  using assms by blast

lemma symmetry_of_impediment_would_make_a_prior_marriage_nullify_later_orders:
  fixes marriage orders :: "'e"
    and barsSubsequent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "barsSubsequent orders marriage"
      "(\<forall> x y. barsSubsequent x y \<longrightarrow> barsSubsequent y x)"
  shows "barsSubsequent marriage orders"
  using assms by blast

lemma the_precedent_of_religious_profession_compares_the_cases_of_a_deceased_or_consenting_spouse:
  fixes profession orders :: "'e"
    and vowsContinence allowedInTheseCases :: "'e \<Rightarrow> bool"
  assumes "vowsContinence profession \<and> allowedInTheseCases profession"
      "vowsContinence orders"
      "(\<forall> x y. vowsContinence x \<longrightarrow> allowedInTheseCases x \<longrightarrow> vowsContinence y \<longrightarrow> allowedInTheseCases y)"
  shows "allowedInTheseCases orders"
  using assms by blast

lemma later_service_to_another_person_and_divine_service_in_orders_are_compared_without_erasing_the_prior_marriage:
  fixes civilService orders :: "'e"
    and service mayFollowMarriage :: "'e \<Rightarrow> bool"
  assumes "service civilService \<and> mayFollowMarriage civilService"
      "service orders"
      "(\<forall> x y. service x \<longrightarrow> mayFollowMarriage x \<longrightarrow> service y \<longrightarrow> mayFollowMarriage y)"
  shows "mayFollowMarriage orders"
  using assms by blast

lemma the_ordinands_waiver_of_his_own_claim_does_not_forfeit_the_prior_claim_held_by_his_spouse:
  fixes ordinand wife :: "'e"
    and mayRequest owesResponse :: "'e \<Rightarrow> bool"
  assumes "\<not> mayRequest ordinand"
      "mayRequest wife"
      "(\<forall> x. mayRequest x \<longrightarrow> owesResponse ordinand)"
  shows "\<not> mayRequest ordinand \<and> owesResponse ordinand"
  using assms by blast

lemma knowing_consent_to_the_solemn_undertaking_and_its_absence_have_different_consequences_for_the_spouse:
  fixes consenting unknowing :: "'e"
    and undertakesContinence mustEnterReligion :: "'e \<Rightarrow> bool"
  assumes "undertakesContinence consenting \<and> \<not> mustEnterReligion consenting"
      "\<not> undertakesContinence unknowing"
  shows "((\<exists> x. undertakesContinence x \<and> \<not> mustEnterReligion x)) \<and> ((\<exists> x. \<not> undertakesContinence x))"
  using assms by blast

lemma a_ministerial_interval_that_would_deprive_a_spouse_of_an_existing_claim_gives_a_reason_to_require_her_consent_even_in_the_east:
  fixes interval :: "'e"
    and interruptsClaim consentObtained lawfullyDeprives :: "'e \<Rightarrow> bool"
  assumes "interruptsClaim interval"
      "\<not> consentObtained interval"
      "(\<forall> x. interruptsClaim x \<longrightarrow> lawfullyDeprives x \<longrightarrow> consentObtained x)"
  shows "\<not> lawfullyDeprives interval"
  using assms by blast

lemma the_widows_restriction_is_attributed_to_her_consent_and_is_absent_in_the_case_of_an_unilateral_ordination:
  fixes consenting unconsenting :: "'e"
    and consentGiven restrictedAsWidow :: "'e \<Rightarrow> bool"
  assumes "consentGiven consenting \<and> \<not> consentGiven unconsenting"
      "(\<forall> x. restrictedAsWidow x \<longleftrightarrow> consentGiven x)"
  shows "restrictedAsWidow consenting \<and> \<not> restrictedAsWidow unconsenting"
  using assms by blast

lemma an_obstacle_to_human_consent_can_prevent_a_marriage_without_preventing_a_character_with_a_distinct_sacramental_cause:
  fixes earlierOrder earlierMarriage :: "'e"
    and canConsentToNewUnion newMarriage receivesCharacter :: "'e \<Rightarrow> bool"
  assumes "\<not> canConsentToNewUnion earlierOrder"
      "(\<forall> x. newMarriage x \<longrightarrow> canConsentToNewUnion x)"
      "receivesCharacter earlierMarriage"
  shows "\<not> newMarriage earlierOrder \<and> receivesCharacter earlierMarriage"
  using assms by blast

end
