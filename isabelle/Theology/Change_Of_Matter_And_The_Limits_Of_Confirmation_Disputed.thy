theory Change_Of_Matter_And_The_Limits_Of_Confirmation_Disputed
  imports Sincere_Intention_And_The_Two_Debts_Of_An_Oath_Disputed
begin

lemma the_parallel_with_past_truth_depends_on_treating_future_matter_as_equally_fixed:
  fixes fixedMatter mayChangeItsMatter :: "'a \<Rightarrow> bool"
    and futureUndertaking :: "'a"
  assumes "fixedMatter futureUndertaking"
    "\<forall> a. fixedMatter a \<longrightarrow> \<not> mayChangeItsMatter a"
  shows "\<not> mayChangeItsMatter futureUndertaking"
  using assms by blast

lemma the_objection_from_the_beneficiarys_own_inability_to_release_needs_a_comparison_of_authority:
  fixes canRelease :: "'p \<Rightarrow> bool"
    and beneficiary :: "'p"
  assumes "\<not> canRelease beneficiary"
    "\<forall> p. canRelease p \<longrightarrow> canRelease beneficiary"
  shows "\<not> (\<exists> p. canRelease p)"
  using assms by blast

lemma a_limit_on_the_power_of_every_bishop_does_not_by_itself_exclude_each_authorized_release:
  fixes hasCompetence :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and bishop superior :: "'p"
    and matter :: "'a"
  assumes "\<not> hasCompetence bishop matter"
    "hasCompetence superior matter"
  shows "(\<not> (\<forall> p. hasCompetence p matter)) \<and> (\<exists> p. hasCompetence p matter)"
  using assms by blast

lemma the_contrary_transfers_dispensability_from_a_vow_under_a_comparison_of_obligations:
  fixes stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and dispensable :: "'a \<Rightarrow> bool"
    and vow oath :: "'a"
  assumes "stronger vow oath"
    "dispensable vow"
    "\<forall> a b. stronger a b \<longrightarrow> dispensable a \<longrightarrow> dispensable b"
  shows "dispensable oath"
  using assms by blast

lemma the_dispensation_argument_for_vows_applies_to_the_changed_matter_of_a_promissory_oath:
  fixes remainsWithinOath dueInFidelity :: "'a \<Rightarrow> bool"
    and alteredCase :: "'a"
  assumes "\<forall> a. remainsWithinOath a \<longrightarrow> dueInFidelity a"
    "\<not> remainsWithinOath alteredCase"
  shows "(\<forall> a. remainsWithinOath a \<longrightarrow> dueInFidelity a) \<and> \<not> (\<forall> a. remainsWithinOath a)"
  using assms by (rule removing_a_case_from_the_matter_of_a_vow_preserves_the_general_duty_to_perform_what_it_still_covers)

lemma waiving_ones_own_benefit_and_waiving_a_promise_made_for_another_are_different_title_claims:
  fixes ownBenefit reservesDecision mayRelease :: "'a \<Rightarrow> bool"
    and service alms conditioned :: "'a"
  assumes "ownBenefit service"
    "\<not> ownBenefit alms"
    "\<not> reservesDecision alms"
    "reservesDecision conditioned"
    "\<forall> a. mayRelease a \<longleftrightarrow> (ownBenefit a \<or> reservesDecision a)"
  shows "mayRelease service \<and> \<not> mayRelease alms \<and> mayRelease conditioned"
  using assms by blast

lemma a_manifestly_unjust_undertaking_requires_no_intervening_dispensation_to_exclude_its_performance:
  fixes fittingMatter dutyOfFidelity :: "'a \<Rightarrow> bool"
    and plainlyWrong :: "'a"
  assumes "\<not> fittingMatter plainlyWrong"
    "\<forall> a. dutyOfFidelity a \<longrightarrow> fittingMatter a"
  shows "\<not> dutyOfFidelity plainlyWrong"
  using assms by (rule fidelity_does_not_impose_a_work_that_fails_the_conditions_of_fitting_vowed_matter)

lemma the_general_value_of_confirmation_entails_unrestricted_swearing_only_if_every_situation_calls_for_this_means:
  fixes mayConfirm maySwear :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. mayConfirm s"
    "\<forall> s. mayConfirm s \<longrightarrow> maySwear s"
  shows "\<forall> s. maySwear s"
  using assms by blast

lemma ordinary_practice_and_the_relative_rank_of_invoked_objects_are_separate_premises_in_the_objection:
  fixes customary allowable :: "'a \<Rightarrow> bool"
    and byGod onGospels :: "'a"
  assumes "customary byGod"
    "\<forall> a. customary a \<longrightarrow> allowable a"
    "allowable byGod \<longrightarrow> allowable onGospels"
  shows "allowable onGospels"
  using assms by blast

lemma opposed_grounds_of_exemption_require_disjoint_effects_only_under_the_objectors_extra_assumption:
  fixes insufficientAuthority eminentAuthority exempt :: "'p \<Rightarrow> bool"
    and young minister :: "'p"
  assumes "insufficientAuthority young"
    "eminentAuthority minister"
    "\<forall> p. insufficientAuthority p \<longrightarrow> exempt p"
    "\<forall> p. eminentAuthority p \<longrightarrow> exempt p"
  shows "exempt young \<and> exempt minister"
  using assms by blast

lemma the_angels_oath_in_revelation_gives_a_comparison_only_if_the_reason_for_swearing_transfers:
  fixes exalted swears :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "exalted angel"
    "swears angel"
  shows "\<not> (\<forall> p. exalted p \<longrightarrow> \<not> swears p)"
  using assms by blast

lemma the_cited_canonical_inquiry_allows_a_priest_to_answer_by_his_consecration_in_place_of_an_oath:
  fixes admissible sworn :: "'a \<Rightarrow> bool"
    and answerByConsecration :: "'a"
  assumes "admissible answerByConsecration"
    "\<not> sworn answerByConsecration"
  shows "\<not> (\<forall> a. admissible a \<longrightarrow> sworn a)"
  using assms by blast

lemma the_ability_to_supply_confirmation_and_the_need_to_supply_it_are_independent_conditions:
  fixes canConfirm needsConfirmation mayRequireOath :: "'p \<Rightarrow> bool"
    and unable alreadyTrusted :: "'p"
  assumes "\<not> canConfirm unable"
    "\<not> needsConfirmation alreadyTrusted"
    "\<forall> p. mayRequireOath p \<longrightarrow> canConfirm p \<and> needsConfirmation p"
  shows "\<not> mayRequireOath unable \<and> \<not> mayRequireOath alreadyTrusted"
  using assms by blast

lemma ranking_by_the_object_invoked_can_differ_from_ranking_by_the_deliberateness_of_the_speakers_manner:
  fixes higherObject moreDeliberate :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and byGod onGospels :: "'a"
  assumes "higherObject byGod onGospels"
    "moreDeliberate onGospels byGod"
    "\<forall> a b. moreDeliberate a b \<longrightarrow> \<not> moreDeliberate b a"
  shows "\<not> (\<forall> a b. higherObject a b \<longrightarrow> moreDeliberate a b)"
  using assms by blast

datatype witness_authority_rank = Lacking_Authority | Adequate_Authority | Exceptional_Authority

fun requires_ordinary_confirmation :: "witness_authority_rank \<Rightarrow> bool" where
  "requires_ordinary_confirmation Lacking_Authority = False"
| "requires_ordinary_confirmation Adequate_Authority = True"
| "requires_ordinary_confirmation Exceptional_Authority = False"

lemma excess_and_defect_can_both_lie_outside_the_interval_in_which_an_oath_is_to_be_required:
  "\<not> requires_ordinary_confirmation Lacking_Authority \<and> requires_ordinary_confirmation Adequate_Authority
   \<and> \<not> requires_ordinary_confirmation Exceptional_Authority" by simp

lemma the_angels_oath_can_signify_an_immutable_disposition_without_signifying_a_defect_in_the_angels_credibility:
  fixes signifiesFirmDisposition presupposesUnreliableSpeaker :: "'a \<Rightarrow> bool"
    and angelsOath :: "'a"
  assumes "signifiesFirmDisposition angelsOath"
    "\<not> presupposesUnreliableSpeaker angelsOath"
  shows "\<not> (\<forall> a. signifiesFirmDisposition a \<longrightarrow> presupposesUnreliableSpeaker a)"
  using assms by blast

end
