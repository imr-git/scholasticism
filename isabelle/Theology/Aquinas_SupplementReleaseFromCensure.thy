theory Aquinas_SupplementReleaseFromCensure
  imports Aquinas_SupplementAssociationAndObligation
begin

lemma a_stronger_bond_would_entail_the_power_to_release_a_lesser_one_only_if_the_forums_were_nested:
  fixes priest :: "'e"
    and fault censure :: "'f"
    and stronger :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and mayRelease :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "stronger fault censure"
      "mayRelease priest fault"
      "(\<forall> x y z. stronger y z \<longrightarrow> mayRelease x y \<longrightarrow> mayRelease x z)"
  shows "mayRelease priest censure"
  using assms by blast

lemma a_past_fault_as_occasional_cause_of_a_sentence_need_not_be_its_continuing_condition:
  fixes person :: "'e"
    and pardonedFault remainsUnderSentence :: "'e \<Rightarrow> bool"
  assumes "pardonedFault person"
      "remainsUnderSentence person"
  shows "\<not> ((\<forall> x. pardonedFault x \<longrightarrow> \<not> remainsUnderSentence x))"
  using assms by blast

lemma a_judicial_release_requiring_the_power_of_imposition_is_unavailable_to_an_official_without_that_power:
  fixes ordinary :: "'e"
    and sentence :: "'f"
    and canImpose canJudiciallyLift :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> canImpose ordinary sentence"
      "(\<forall> x p. canJudiciallyLift x p \<longrightarrow> canImpose x p)"
  shows "\<not> canJudiciallyLift ordinary sentence"
  using assms by blast

lemma the_external_bond_adds_a_condition_absent_from_release_of_guilt_considered_in_itself:
  fixes comparativeCase :: "'e"
    and canAbsolveGuilt hasExternalJurisdiction canLiftPublicCensure :: "'e \<Rightarrow> bool"
  assumes "canAbsolveGuilt comparativeCase"
      "\<not> hasExternalJurisdiction comparativeCase"
      "(\<forall> x. canLiftPublicCensure x \<longrightarrow> hasExternalJurisdiction x)"
  shows "canAbsolveGuilt comparativeCase \<and> \<not> canLiftPublicCensure comparativeCase"
  using assms by blast

lemma the_prior_removal_of_major_censure_is_a_condition_on_the_sacramental_act_in_the_case_under_discussion:
  fixes person :: "'e"
    and stillExcluded canReceiveSacramentalAbsolution :: "'e \<Rightarrow> bool"
  assumes "stillExcluded person"
      "(\<forall> x. canReceiveSacramentalAbsolution x \<longrightarrow> \<not> stillExcluded x)"
  shows "\<not> canReceiveSacramentalAbsolution person"
  using assms by blast

lemma classifying_release_as_a_spiritual_benefit_precludes_unwilling_release_only_under_a_rule_for_every_spiritual_good:
  fixes release :: "'e"
    and spiritual mayOccurWithoutConsent :: "'e \<Rightarrow> bool"
  assumes "spiritual release"
      "(\<forall> x. spiritual x \<longrightarrow> \<not> mayOccurWithoutConsent x)"
  shows "\<not> mayOccurWithoutConsent release"
  using assms by blast

lemma continued_contumacy_would_bar_release_only_if_its_absence_were_always_necessary:
  fixes person :: "'e"
    and stillContumacious mayBeReleased :: "'e \<Rightarrow> bool"
  assumes "stillContumacious person"
      "(\<forall> x. mayBeReleased x \<longrightarrow> \<not> stillContumacious x)"
  shows "\<not> mayBeReleased person"
  using assms by blast

lemma an_externally_imposed_penalty_can_be_removed_without_the_same_voluntary_act_needed_for_pardon_of_fault:
  fixes sentence :: "'e"
    and imposedFromOutside externallyRemovable :: "'e \<Rightarrow> bool"
  assumes "imposedFromOutside sentence"
      "(\<forall> x. imposedFromOutside x \<longrightarrow> externallyRemovable x)"
  shows "externallyRemovable sentence"
  using assms by blast

lemma knowledge_lost_in_illness_counters_a_universal_rule_of_involuntary_indefeasibility_for_spiritual_goods:
  fixes knowledge :: "'e"
    and spiritual lostWithoutConsent :: "'e \<Rightarrow> bool"
  assumes "spiritual knowledge"
      "lostWithoutConsent knowledge"
  shows "\<not> ((\<forall> x. spiritual x \<longrightarrow> \<not> lostWithoutConsent x))"
  using assms by blast

lemma a_change_in_the_remedial_judgment_can_warrant_release_even_when_contumacy_remains:
  fixes caseAtIssue :: "'e"
    and obstinate releasePromotesRecovery mayRelease :: "'e \<Rightarrow> bool"
  assumes "obstinate caseAtIssue"
      "releasePromotesRecovery caseAtIssue"
      "(\<forall> x. releasePromotesRecovery x \<longrightarrow> mayRelease x)"
  shows "obstinate caseAtIssue \<and> mayRelease caseAtIssue"
  using assms by blast

lemma the_link_between_remissions_of_fault_transfers_to_legal_sentences_only_if_the_sentences_share_the_same_common_ground:
  fixes first second :: "'e"
    and lifted :: "'e \<Rightarrow> bool"
    and sharesGround :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "lifted first"
      "sharesGround first second"
      "(\<forall> x y. sharesGround x y \<longrightarrow> lifted x \<longrightarrow> lifted y)"
  shows "lifted second"
  using assms by blast

lemma release_from_one_sentence_would_require_complete_communion_only_if_no_release_could_be_partial:
  fixes person :: "'e"
    and stillOutside releasedFromOne :: "'e \<Rightarrow> bool"
  assumes "stillOutside person"
      "(\<forall> x. releasedFromOne x \<longrightarrow> \<not> stillOutside x)"
  shows "\<not> releasedFromOne person"
  using assms by blast

lemma two_independent_penalties_allow_a_release_limited_to_one_of_them:
  fixes first second :: "'e"
    and lifted remainsBound :: "'e \<Rightarrow> bool"
  assumes "lifted first"
      "\<not> lifted second"
      "(\<forall> x. \<not> lifted x \<longrightarrow> remainsBound x)"
  shows "lifted first \<and> remainsBound second"
  using assms remission_of_one_independent_censure_need_not_remove_another by metis

lemma a_common_condition_for_two_pardons_does_not_make_two_independent_disciplinary_releases_equivalent:
  fixes person :: "'e"
    and restored pardonFirst pardonSecond firstCensureLifted secondCensureLifted :: "'e \<Rightarrow> bool"
  assumes "pardonFirst person \<longleftrightarrow> restored person"
      "pardonSecond person \<longleftrightarrow> restored person"
      "firstCensureLifted person \<and> \<not> secondCensureLifted person"
  shows "(pardonFirst person \<longleftrightarrow> pardonSecond person) \<and> \<not> (firstCensureLifted person \<longleftrightarrow> secondCensureLifted person)"
  using assms by blast

lemma removing_one_of_two_existing_grounds_does_not_remove_every_ground_of_exclusion:
  fixes discharged outstanding :: "'e"
    and stillGround :: "'e \<Rightarrow> bool"
  assumes "\<not> stillGround discharged"
      "stillGround outstanding"
  shows "((\<exists> x. \<not> stillGround x)) \<and> \<not> ((\<forall> x. \<not> stillGround x))"
  using assms by blast

datatype historical_ground_of_censure = LesserGround | JudicialGround | StatutoryGround
record historical_release_case =
  ground :: historical_ground_of_censure
  may_pardon_participation :: bool
  sentencing_judge_or_superior :: bool
  ordinary_authority_by_law :: bool
  reservation_applies :: bool
  has_reserved_authority :: bool

definition ordinary_release where
  "ordinary_release c = (case ground c of
      LesserGround \<Rightarrow> may_pardon_participation c
    | JudicialGround \<Rightarrow> sentencing_judge_or_superior c
    | StatutoryGround \<Rightarrow> (if reservation_applies c then has_reserved_authority c
                         else ordinary_authority_by_law c))"

lemma a_reservation_has_different_consequences_for_judicial_and_statutory_censures:
  fixes c :: historical_release_case
  assumes "sentencing_judge_or_superior c" "reservation_applies c" "\<not> has_reserved_authority c"
  shows "ordinary_release (c\<lparr>ground := JudicialGround\<rparr>) \<and> \<not> ordinary_release (c\<lparr>ground := StatutoryGround\<rparr>)"
  using assms by (simp add: ordinary_release_def)

end
