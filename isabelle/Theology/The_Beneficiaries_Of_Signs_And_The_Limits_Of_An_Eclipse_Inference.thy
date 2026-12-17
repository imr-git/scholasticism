theory The_Beneficiaries_Of_Signs_And_The_Limits_Of_An_Eclipse_Inference
  imports Cana_The_Works_Of_Others_And_The_Ground_Of_Inference
begin

lemma greater_dignity_of_angels_requires_an_identical_visible_work_only_if_the_sign_is_distributed_by_rank:
  fixes angel demon :: "'p"
    and fitsSameWork :: "'p \<Rightarrow> bool"
    and higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "higher angel demon"
    "\<not> fitsSameWork angel"
    "\<forall> p q. higher p q \<longrightarrow> fitsSameWork q \<longrightarrow> fitsSameWork p"
  shows "\<not> fitsSameWork demon"
  using assms by blast

lemma reconciliation_with_good_angels_and_release_from_hostile_spirits_call_for_different_signs:
  fixes appearance release :: "'e"
    and signifiesFellowship removesDominion :: "'e \<Rightarrow> bool"
  assumes "signifiesFellowship appearance \<and> \<not> removesDominion appearance"
    "removesDominion release"
  shows "(signifiesFellowship appearance \<and> removesDominion release) \<and> appearance \<noteq> release"
  using assms by auto

lemma a_sign_would_frustrate_the_passion_only_if_recognition_of_the_power_revealed_the_hidden_result_of_the_passion:
  fixes liberation :: "'e"
    and effectShown knowsOutcome :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsOutcome liberation"
    "\<forall> e. effectShown e \<longrightarrow> knowsOutcome e"
  shows "\<not> effectShown liberation"
  using assms by blast

lemma conjecture_about_sonship_from_temporal_works_does_not_amount_to_foreknowledge_of_the_effect_of_the_passion:
  fixes christ :: "'p"
    and showsPower showsWeakness suspected certainlyKnown outcomeForeseen :: "'p \<Rightarrow> bool"
  assumes "showsPower christ \<and> showsWeakness christ"
    "\<forall> p. showsPower p \<longrightarrow> suspected p"
    "\<forall> p. showsWeakness p \<longrightarrow> \<not> certainlyKnown p"
    "\<not> outcomeForeseen christ"
  shows "(suspected christ \<and> \<not> certainlyKnown christ) \<and> \<not> (\<forall> p. suspected p \<longrightarrow> outcomeForeseen p)"
proof -
  have distinction: "(suspected christ \<and> \<not> certainlyKnown christ) \<and> \<not> (\<forall> p. suspected p \<longrightarrow> certainlyKnown p)" by (rule conjecture_from_temporal_works_can_coexist_with_uncertainty_about_the_identity_of_the_hungry_man[where christ=christ and showsPower=showsPower and showsWeakness=showsWeakness and suspected=suspected and certainlyKnown=certainlyKnown, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma excluding_a_spirit_as_an_authorized_witness_excludes_the_sign_only_if_its_subject_must_also_be_its_beneficiary:
  fixes demon :: "'p"
    and appropriateRecipient authorizedPraise :: "'p \<Rightarrow> bool"
  assumes "\<not> authorizedPraise demon"
    "\<forall> p. appropriateRecipient p \<longrightarrow> authorizedPraise p"
  shows "\<not> appropriateRecipient demon"
  using assms by blast

lemma the_truth_of_a_particular_utterance_does_not_make_its_source_an_authorized_teacher:
  fixes speaker :: "'p"
    and trueClaim falseClaim :: "'c"
    and utters :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and trueContent trusted :: "'c \<Rightarrow> bool"
  assumes "utters speaker trueClaim \<and> utters speaker falseClaim"
    "trueContent trueClaim \<and> \<not> trueContent falseClaim"
    "\<forall> c. trusted c \<longrightarrow> trueContent c"
  shows "(\<exists> c. utters speaker c \<and> trueContent c) \<and> \<not> (\<forall> c. utters speaker c \<longrightarrow> trusted c)"
  using assms by blast

lemma a_cure_accompanied_by_a_temporary_loss_is_excluded_only_if_benefit_requires_the_absence_of_all_loss:
  fixes event :: "'e"
    and temporaryLoss fitting :: "'e \<Rightarrow> bool"
  assumes "temporaryLoss event"
    "\<forall> e. fitting e \<longrightarrow> \<not> temporaryLoss e"
  shows "\<not> fitting event"
  using assms by blast

lemma a_temporary_affliction_in_the_reported_cure_does_not_entail_the_failure_of_its_later_restoration:
  fixes during later :: "'t"
    and seemsDead restored :: "'t \<Rightarrow> bool"
  assumes "seemsDead during \<and> \<not> restored during"
    "restored later"
  shows "(seemsDead during \<and> restored later) \<and> during \<noteq> later"
  using assms by auto

lemma the_promise_in_zechariah_supplies_a_scriptural_description_of_the_removal_taken_as_the_end_of_the_sign:
  fixes promisedWork :: "'e"
    and removal promised :: "'e \<Rightarrow> bool"
  assumes "removal promisedWork \<and> promised promisedWork"
  shows "\<exists> e. removal e \<and> promised e"
  using assms by blast

lemma the_aristotelian_premise_of_inalterability_excludes_a_heavenly_sign_if_every_change_of_course_is_corruption:
  fixes sign :: "'e"
    and changeCourse corrupts fitting :: "'e \<Rightarrow> bool"
  assumes "changeCourse sign"
    "\<forall> e. changeCourse e \<longrightarrow> corrupts e"
    "\<forall> e. fitting e \<longrightarrow> \<not> corrupts e"
  shows "\<not> fitting sign"
  using assms by blast

lemma a_change_in_the_course_of_a_created_thing_does_not_amount_to_annihilating_its_nature_if_its_created_dependence_is_preserved:
  fixes event :: "'e"
    and changesCourse retainsNature corrupts :: "'e \<Rightarrow> bool"
  assumes "changesCourse event"
    "retainsNature event"
    "\<forall> e. corrupts e \<longrightarrow> \<not> retainsNature e"
  shows "(changesCourse event \<and> \<not> corrupts event) \<and> \<not> (\<forall> e. changesCourse e \<longrightarrow> corrupts e)"
  using assms by blast

lemma absence_of_an_astronomical_report_disproves_an_event_only_if_detection_and_reporting_were_guaranteed:
  fixes darkness :: "'e"
    and motionDisturbed observed reported :: "'e \<Rightarrow> bool"
  assumes "\<not> reported darkness"
    "\<forall> e. motionDisturbed e \<longrightarrow> observed e"
    "\<forall> e. observed e \<longrightarrow> reported e"
  shows "\<not> motionDisturbed darkness"
  using assms by blast

lemma an_obscuration_at_lunar_opposition_cannot_be_an_ordinary_solar_eclipse:
  fixes passion :: "'e"
    and darkness opposition conjunction ordinarySolarEclipse :: "'e \<Rightarrow> bool"
  assumes "darkness passion"
    "opposition passion"
    "\<forall> e. ordinarySolarEclipse e \<longrightarrow> conjunction e"
    "\<forall> e. opposition e \<longrightarrow> \<not> conjunction e"
  shows "(darkness passion \<and> \<not> ordinarySolarEclipse passion) \<and> \<not> (\<forall> e. darkness e \<longrightarrow> ordinarySolarEclipse e)"
  using assms by blast

lemma a_refusal_during_teaching_would_exclude_a_sign_at_death_only_with_an_order_of_fittingness_carrying_the_refusal_over:
  fixes ministry passion :: "'t"
    and granted :: "'t \<Rightarrow> bool"
  assumes "\<not> granted ministry"
    "granted passion \<longrightarrow> granted ministry"
  shows "\<not> granted passion"
  using assms by blast

lemma a_sign_at_the_passion_can_serve_a_distinct_manifestation_from_the_heavenly_sign_previously_demanded:
  fixes demanded passion :: "'s"
    and granted manifestsInWeakness :: "'s \<Rightarrow> bool"
  assumes "\<not> granted demanded"
    "granted passion"
    "manifestsInWeakness passion"
  shows "(demanded \<noteq> passion \<and> (\<exists> s. granted s)) \<and> manifestsInWeakness passion"
proof -
  have earlier: "(demanded \<noteq> passion \<and> (\<exists> s. granted s)) \<and> \<not> (\<forall> s. \<not> granted s)" by (rule refusing_the_requested_heavenly_sign_is_compatible_with_granting_a_different_sign[where requested=demanded and other=passion and granted=granted, OF assms(1,2)])
  with assms(3) show ?thesis by blast
qed

lemma lukes_duration_and_report_of_darkness_do_not_determine_the_physical_explanation:
  fixes event :: "'e"
    and dark :: "'e \<Rightarrow> bool"
    and endsAtHour :: "'e \<Rightarrow> nat"
  assumes "dark event \<and> endsAtHour event = 9"
  shows "\<exists> e. dark e \<and> endsAtHour e = 9"
  using assms by blast

end
