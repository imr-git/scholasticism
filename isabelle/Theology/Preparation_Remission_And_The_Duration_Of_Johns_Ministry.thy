theory Preparation_Remission_And_The_Duration_Of_Johns_Ministry
  imports The_Precursors_Commission_And_The_Name_Of_His_Baptism
begin

lemma marks_phrase_for_remission_entails_conferral_by_john_only_if_a_rites_end_is_its_immediate_effect:
  fixes john :: "'r"
    and aimsAtRemission remits confersGrace :: "'r \<Rightarrow> bool"
  assumes "aimsAtRemission john"
    "\<forall> r. aimsAtRemission r \<longrightarrow> remits r"
    "\<forall> r. remits r \<longrightarrow> confersGrace r"
  shows "confersGrace john"
  using assms by blast

lemma the_one_who_preaches_a_later_baptism_need_not_be_its_giver_and_the_baptism_he_gives_can_have_a_preparatory_purpose:
  fixes johns christs :: "'r"
    and givenByJohn preachedByJohn confersRemission :: "'r \<Rightarrow> bool"
  assumes "givenByJohn johns \<and> \<not> confersRemission johns"
    "preachedByJohn christs \<and> confersRemission christs"
    "\<not> givenByJohn christs"
  shows "(johns \<noteq> christs \<and> preachedByJohn christs) \<and> \<not> (\<forall> r. preachedByJohn r \<longrightarrow> givenByJohn r)"
  using assms by auto

lemma confession_aiming_at_remission_would_identify_the_water_rite_as_the_source_of_grace_only_if_the_two_effects_were_immediate_and_inseparable:
  fixes john :: "'r"
    and accompaniedByConfession aimedAtRemission confersGrace :: "'r \<Rightarrow> bool"
  assumes "accompaniedByConfession john"
    "\<forall> r. accompaniedByConfession r \<longrightarrow> aimedAtRemission r"
    "\<forall> r. aimedAtRemission r \<longrightarrow> confersGrace r"
  shows "confersGrace john"
  using assms by blast

lemma a_confession_ordered_to_later_remission_does_not_assign_its_effect_to_the_preceding_water_rite:
  fixes jordan later :: "'t"
    and confession remission :: "'t \<Rightarrow> bool"
  assumes "confession jordan"
    "\<not> remission jordan"
    "remission later"
  shows "(confession jordan \<and> remission later) \<and> jordan \<noteq> later"
  using assms by auto

lemma a_fortiori_from_circumcision_requires_remission_to_increase_with_a_rites_likeness_to_christian_baptism:
  fixes circumcision john :: "'r"
    and nearer :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and remits :: "'r \<Rightarrow> bool"
  assumes "nearer john circumcision"
    "remits circumcision"
    "\<forall> r s. nearer r s \<longrightarrow> remits s \<longrightarrow> remits r"
  shows "remits john"
  using assms by blast

lemma distinguishing_the_instituted_ends_of_circumcision_and_johns_rite_blocks_an_inference_from_resemblance_to_a_common_effect:
  fixes law john :: "'r"
    and institutedAsRemedy solelyPreparatory :: "'r \<Rightarrow> bool"
    and similar :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "institutedAsRemedy law"
    "solelyPreparatory john"
    "\<forall> r. solelyPreparatory r \<longrightarrow> \<not> institutedAsRemedy r"
    "similar john law"
  shows "(institutedAsRemedy law \<and> \<not> institutedAsRemedy john) \<and> \<not> (\<forall> r s. similar r s \<longrightarrow> institutedAsRemedy s \<longrightarrow> institutedAsRemedy r)"
  using assms by blast

lemma gregorys_water_and_spirit_distinction_excludes_conferral_of_grace_by_a_rite_that_cannot_release_sins:
  fixes john :: "'r"
    and inWater releasesSin givesGrace :: "'r \<Rightarrow> bool"
  assumes "inWater john"
    "\<not> releasesSin john"
    "\<forall> r. givesGrace r \<longrightarrow> releasesSin r"
  shows "inWater john \<and> \<not> givesGrace john"
  using assms by blast

lemma the_purpose_of_baptizing_christ_excludes_other_recipients_only_if_it_exhausts_the_rites_recipient_conditions:
  fixes christ :: "'p"
    and receives uniqueRole :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> uniqueRole p"
    "\<forall> p. uniqueRole p \<longrightarrow> p = christ"
  shows "\<forall> p. receives p \<longrightarrow> p = christ"
  using assms by blast

lemma one_rite_can_be_fitting_for_christs_baptism_and_for_a_different_recipient_being_prepared:
  fixes christ other :: "'p"
    and receives prepared :: "'p \<Rightarrow> bool"
  assumes "other \<noteq> christ"
    "receives christ"
    "prepared other"
    "\<forall> p. prepared p \<longrightarrow> receives p"
  shows "(receives christ \<and> receives other) \<and> \<not> (\<forall> p. receives p \<longrightarrow> p = christ)"
  using assms by blast

lemma the_dilemma_about_giving_to_or_receiving_from_the_rite_excludes_other_recipients_only_after_restricting_what_they_might_receive:
  fixes other :: "'p"
    and receives receivesGrace givesSanctity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> receivesGrace p \<or> givesSanctity p"
    "\<not> receivesGrace other"
    "\<not> givesSanctity other"
  shows "\<not> receives other"
  using assms by blast

lemma receiving_a_sign_of_repentance_supplies_a_third_case_beyond_conferring_sanctity_and_receiving_grace_from_johns_rite:
  fixes other :: "'p"
    and receives receivesSign givenGrace givesSanctity :: "'p \<Rightarrow> bool"
  assumes "receives other \<and> receivesSign other"
    "\<not> givenGrace other \<and> \<not> givesSanctity other"
  shows "receivesSign other \<and> \<not> (\<forall> p. receives p \<longrightarrow> givenGrace p \<or> givesSanctity p)"
  using assms by blast

lemma the_preparatory_and_completed_rites_have_the_same_recipients_only_if_their_requirements_coincide:
  fixes child :: "'p"
    and christsScope johnsScope :: "'p \<Rightarrow> bool"
  assumes "christsScope child"
    "\<not> johnsScope child"
  shows "\<not> (\<forall> p. christsScope p \<longleftrightarrow> johnsScope p)"
  using assms by blast

lemma a_preparatory_rite_requiring_the_recipients_own_repentance_can_have_narrower_scope_than_the_later_baptism:
  fixes child :: "'p"
    and johns christs personalRepentance :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. johns p \<longrightarrow> personalRepentance p"
    "\<not> personalRepentance child"
    "christs child"
  shows "(christs child \<and> \<not> johns child) \<and> \<not> (\<forall> p. christs p \<longrightarrow> johns p)"
  using assms by blast

lemma luke_names_the_people_and_jesus_in_one_baptismal_scene:
  fixes jesus other :: "'p"
    and received :: "'p \<Rightarrow> bool"
  assumes "received jesus"
    "received other"
    "other \<noteq> jesus"
  shows "received jesus \<and> \<not> (\<forall> p. received p \<longrightarrow> p = jesus)"
  using assms by blast

lemma the_testimonies_at_christs_baptism_exhaust_johns_task_only_if_manifestation_at_that_event_is_already_complete_for_all_relevant_hearers:
  fixes atJordan :: "'t"
    and signsGiven complete noFurtherTask :: "'t \<Rightarrow> bool"
  assumes "signsGiven atJordan"
    "\<forall> t. signsGiven t \<longrightarrow> complete t"
    "\<forall> t. complete t \<longrightarrow> noFurtherTask t"
  shows "noFurtherTask atJordan"
  using assms by blast

lemma one_genuine_manifestation_does_not_complete_an_office_while_some_hearers_still_require_its_testimony:
  fixes hearer :: "'p"
    and informed :: "'p \<Rightarrow> bool"
    and witnessedAtJordan complete :: "bool"
  assumes "witnessedAtJordan"
    "\<not> informed hearer"
    "complete \<longrightarrow> (\<forall> p. informed p)"
  shows "witnessedAtJordan \<and> \<not> complete"
  using assms by blast

lemma the_statement_that_johns_baptism_ceased_after_christs_baptism_fixes_no_equal_date_without_a_further_reading_of_immediacy:
  fixes jordan cessation :: "'t"
    and atOrAfter :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "atOrAfter cessation jordan"
    "\<forall> t. atOrAfter t jordan \<longrightarrow> t = jordan"
  shows "cessation = jordan"
  using assms by blast

lemma johns_baptism_can_cease_at_his_imprisonment_while_continuing_for_a_time_after_christs_baptism:
  fixes jordan custody cessation :: "nat"
  assumes "jordan < custody"
    "cessation = custody"
  shows "jordan < cessation \<and> cessation \<noteq> jordan"
  using assms by arith

lemma the_beginning_of_christs_baptism_would_end_johns_immediately_only_if_one_preparatory_rite_and_the_other_rites_start_could_not_overlap:
  fixes jordan :: "'t"
    and newRiteReady johnContinues :: "'t \<Rightarrow> bool"
  assumes "newRiteReady jordan"
    "\<forall> t. newRiteReady t \<longrightarrow> \<not> johnContinues t"
  shows "\<not> johnContinues jordan"
  using assms by blast

lemma the_completed_baptism_of_christ_and_the_unfinished_preparation_of_other_people_can_belong_to_the_same_later_stage:
  fixes afterJordan :: "'t"
    and christAlreadyBaptized directsOthers purpose :: "'t \<Rightarrow> bool"
  assumes "christAlreadyBaptized afterJordan"
    "directsOthers afterJordan"
    "\<forall> t. directsOthers t \<longrightarrow> purpose t"
  shows "(christAlreadyBaptized afterJordan \<and> purpose afterJordan) \<and> \<not> (\<forall> t. christAlreadyBaptized t \<longrightarrow> \<not> purpose t)"
proof -
  have task: "purpose afterJordan" by (rule a_precursors_remaining_task_can_survive_a_single_event[where afterBaptism=afterJordan and stillDirectsHearers=directsOthers and precursorHasPurpose=purpose, OF assms(2,3)])
  from task assms(1) show ?thesis by blast
qed

lemma johns_gospel_reports_a_stage_of_overlapping_activities_after_jesus_had_been_baptized:
  fixes commonTime :: "'t"
    and christsMinistry johnsMinistry afterJordan :: "'t \<Rightarrow> bool"
  assumes "christsMinistry commonTime \<and> johnsMinistry commonTime"
    "\<forall> t. christsMinistry t \<longrightarrow> afterJordan t"
  shows "\<exists> t. afterJordan t \<and> christsMinistry t \<and> johnsMinistry t"
  using assms by blast

end
