theory The_Time_Of_A_Precept_And_The_Senses_Of_A_Saving_Name
  imports Moral_Ceremonial_Obligation The_Two_Senses_Of_Heaven_And_The_Two_Witnesses_At_Bethlehem
begin

lemma the_rule_ending_anticipatory_figures_would_apply_at_the_nativity_only_if_the_signs_proper_content_were_already_fulfilled:
  fixes rite :: "'r"
    and anticipates appropriateAfter appropriateAtBirth :: "'r \<Rightarrow> bool"
  assumes "anticipates rite"
    "\<forall> r. appropriateAfter r \<longrightarrow> \<not> anticipates r"
    "appropriateAtBirth rite \<longrightarrow> appropriateAfter rite"
  shows "\<not> appropriateAtBirth rite"
proof -
  have after: "\<not> appropriateAfter rite" by (rule a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled[where rite=rite and professesStillFuture=anticipates and appropriateAfterFulfillment=appropriateAfter, OF assms(1,2)])
  from after assms(3) show ?thesis by blast
qed

lemma dating_the_fulfillment_of_the_figure_to_the_passion_leaves_a_precept_still_in_force_at_the_earlier_birth:
  fixes birth passion :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and inForce :: "'t \<Rightarrow> bool"
  assumes "before birth passion"
    "\<forall> t. before t passion \<longrightarrow> inForce t"
  shows "inForce birth \<and> (\<exists> t. before t passion \<and> inForce t)"
  using assms by blast

lemma an_inference_from_christian_nonobservance_to_what_christ_should_have_done_requires_imitation_of_the_identical_outward_act:
  fixes circumcision :: "'a"
    and fittingForChrist obligatoryNow :: "'a \<Rightarrow> bool"
  assumes "\<not> obligatoryNow circumcision"
    "\<forall> a. fittingForChrist a \<longrightarrow> obligatoryNow a"
  shows "\<not> fittingForChrist circumcision"
  using assms by blast

lemma the_same_rule_of_obedience_can_select_different_outward_acts_when_precepts_are_indexed_to_time:
  fixes thenTime now :: "'t"
    and rite :: "'a"
    and prescribed fittingObedience :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "prescribed thenTime rite"
    "\<not> prescribed now rite"
    "\<forall> t a. fittingObedience t a \<longleftrightarrow> prescribed t a"
  shows "(fittingObedience thenTime rite \<and> \<not> fittingObedience now rite) \<and> thenTime \<noteq> now"
  using assms by auto

lemma a_remedial_end_would_exclude_christ_from_receiving_the_rite_only_if_every_recipient_needed_its_remedy_personally:
  fixes christ :: "'p"
    and receives needsRemission :: "'p \<Rightarrow> bool"
  assumes "\<not> needsRemission christ"
    "\<forall> p. receives p \<longrightarrow> needsRemission p"
  shows "\<not> receives christ"
  using assms by blast

lemma christs_voluntary_observance_can_exemplify_obedience_and_serve_others_without_permitting_an_inference_to_personal_original_sin:
  fixes christ :: "'p"
    and receives needs exemplifies servesOthers :: "'p \<Rightarrow> bool"
  assumes "receives christ"
    "\<not> needs christ"
    "\<forall> p. receives p \<longrightarrow> exemplifies p"
    "servesOthers christ"
  shows "((exemplifies christ \<and> \<not> needs christ) \<and> servesOthers christ) \<and> \<not> (\<forall> p. receives p \<longrightarrow> needs p)"
proof -
  have obedient: "exemplifies christ \<and> \<not> needs christ" by (rule voluntary_observance_can_model_obedience_without_a_personal_need_for_remission[where christ=christ and undergoesRite=receives and needsRemission=needs and exemplifiesObedience=exemplifies, OF assms(1-3)])
  from obedient assms(1,4) show ?thesis by blast
qed

lemma lukes_report_furnishes_an_instance_of_the_rite_at_the_eighth_day:
  fixes child :: "'p"
    and receivedOn :: "'p \<Rightarrow> nat \<Rightarrow> bool"
  assumes "receivedOn child 8"
  shows "(\<exists> p. receivedOn p 8) \<and> \<not> (\<forall> p. \<not> receivedOn p 8)"
  using assms by blast

lemma prophetic_titles_different_from_jesus_exclude_that_given_name_only_if_every_title_must_be_the_one_literal_name:
  fixes jesus emmanuel :: "'n"
    and prophetic :: "'n \<Rightarrow> bool"
    and givenName :: "'n"
  assumes "prophetic emmanuel"
    "jesus \<noteq> emmanuel"
    "\<forall> n. prophetic n \<longrightarrow> givenName = n"
  shows "givenName \<noteq> jesus"
  using assms by auto

lemma prophetic_titles_can_name_different_grounds_of_one_salvation_without_being_identical_in_wording:
  fixes emmanuel peace :: "'n"
    and salvation :: "'w"
    and namesCause namesEnd :: "'n \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "namesCause emmanuel salvation"
    "namesEnd peace salvation"
    "emmanuel \<noteq> peace"
  shows "\<exists> a b w. a \<noteq> b \<and> namesCause a w \<and> namesEnd b w"
  using assms by blast

lemma earlier_bearers_of_the_name_jesus_disprove_novelty_of_the_word_form:
  fixes predecessor :: "'p"
    and boreJesusBefore :: "'p \<Rightarrow> bool"
    and newWordForm :: "bool"
  assumes "boreJesusBefore predecessor"
    "newWordForm \<longrightarrow> \<not> (\<exists> p. boreJesusBefore p)"
  shows "\<not> newWordForm"
  using assms by blast

lemma a_name_already_used_for_particular_temporal_deliverance_can_have_a_unique_universal_spiritual_reference:
  fixes earlier christ :: "'p"
    and namedJesus temporalRescue universalSpiritual :: "'p \<Rightarrow> bool"
  assumes "namedJesus earlier \<and> temporalRescue earlier \<and> \<not> universalSpiritual earlier"
    "namedJesus christ \<and> universalSpiritual christ"
  shows "(\<exists> p. namedJesus p \<and> universalSpiritual p) \<and> \<not> (\<forall> p. namedJesus p \<longrightarrow> universalSpiritual p)"
  using assms by blast

lemma the_universal_scope_of_salvation_would_exclude_naming_at_circumcision_only_if_the_occasion_narrowed_the_scope_of_the_name:
  fixes outsider :: "'p"
    and benefits circumcised :: "'p \<Rightarrow> bool"
    and nameGivenAtRite :: "bool"
  assumes "benefits outsider \<and> \<not> circumcised outsider"
    "nameGivenAtRite \<longrightarrow> (\<forall> p. benefits p \<longrightarrow> circumcised p)"
  shows "\<not> nameGivenAtRite"
  using assms by blast

lemma a_custom_fixing_the_day_of_naming_does_not_determine_the_scope_of_the_work_the_name_signifies:
  fixes outsider :: "'p"
    and benefits circumcised :: "'p \<Rightarrow> bool"
    and namingOnRitualDay :: "bool"
  assumes "namingOnRitualDay"
    "benefits outsider \<and> \<not> circumcised outsider"
  shows "namingOnRitualDay \<and> \<not> (\<forall> p. benefits p \<longrightarrow> circumcised p)"
  using assms by blast

lemma luke_reports_the_name_jesus_at_the_same_eighth_day_occasion_as_the_rite:
  fixes child :: "'p"
    and jesus :: "'n"
    and receivesOn :: "'p \<Rightarrow> nat \<Rightarrow> bool"
    and namedOn :: "'p \<Rightarrow> 'n \<Rightarrow> nat \<Rightarrow> bool"
  assumes "receivesOn child 8"
    "namedOn child jesus 8"
  shows "\<exists> day. receivesOn child day \<and> namedOn child jesus day"
  using assms by blast

end
