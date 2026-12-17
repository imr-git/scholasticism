theory External_Suggestion_And_Faith_From_Hearing
  imports Lombard_Growth_And_Temptation_Arguments Support_Ownership_And_The_Scope_Of_Observance
begin

lemma testing_an_unknown_power_is_inconsistent_with_prior_knowledge_only_if_that_knowledge_is_already_certain:
  fixes sonship :: "'k"
    and recognized certain tested :: "'k \<Rightarrow> bool"
  assumes "recognized sonship"
    "\<forall> k. recognized k \<longrightarrow> certain k"
    "\<forall> k. tested k \<longrightarrow> \<not> certain k"
  shows "\<not> tested sonship"
  using assms by blast

lemma conjecture_from_temporal_works_can_coexist_with_uncertainty_about_the_identity_of_the_hungry_man:
  fixes christ :: "'p"
    and showsPower showsWeakness suspected certainlyKnown :: "'p \<Rightarrow> bool"
  assumes "showsPower christ \<and> showsWeakness christ"
    "\<forall> p. showsPower p \<longrightarrow> suspected p"
    "\<forall> p. showsWeakness p \<longrightarrow> \<not> certainlyKnown p"
  shows "(suspected christ \<and> \<not> certainlyKnown christ) \<and> \<not> (\<forall> p. suspected p \<longrightarrow> certainlyKnown p)"
  using assms by blast

lemma the_mission_to_undo_an_adversarys_works_would_exclude_suffering_them_if_passivity_were_incompatible_with_that_mission:
  fixes christ :: "'p"
    and overcomes undergoes :: "'p \<Rightarrow> bool"
  assumes "overcomes christ"
    "\<forall> p. overcomes p \<longrightarrow> \<not> undergoes p"
  shows "\<not> undergoes christ"
  using assms by blast

lemma a_freely_accepted_encounter_can_be_undergone_in_justice_without_coercion_or_an_appeal_to_superior_power:
  fixes christ :: "'p"
    and willinglyFaces undergoes coerced actsJustly :: "'p \<Rightarrow> bool"
  assumes "willinglyFaces christ"
    "undergoes christ"
    "actsJustly christ"
    "\<forall> p. willinglyFaces p \<longrightarrow> \<not> coerced p"
  shows "(undergoes christ \<and> actsJustly christ \<and> \<not> coerced christ) \<and> \<not> (\<forall> p. undergoes p \<longrightarrow> coerced p)"
  using assms by blast

lemma exclusion_of_one_source_of_temptation_excludes_a_second_only_if_the_sources_are_inseparable:
  fixes christ :: "'p"
    and flesh world enemy :: "'p \<Rightarrow> bool"
  assumes "\<not> flesh christ \<and> \<not> world christ"
    "\<forall> p. enemy p \<longrightarrow> flesh p \<or> world p"
  shows "\<not> enemy christ"
  using assms by blast

lemma an_unconsented_external_suggestion_can_befall_christ_without_the_interior_disorder_denied_of_him:
  fixes christ :: "'p"
    and suggested consents guilty disorder :: "'p \<Rightarrow> bool"
  assumes "suggested christ"
    "\<not> consents christ"
    "\<forall> p. guilty p \<longrightarrow> consents p"
    "\<not> disorder christ"
  shows "((\<not> guilty christ \<and> \<not> (\<forall> p. suggested p \<longrightarrow> guilty p)) \<and> suggested christ) \<and> \<not> disorder christ"
proof -
  have distinction: "\<not> guilty christ \<and> \<not> (\<forall> p. suggested p \<longrightarrow> guilty p)" by (rule an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=christ and suggested=suggested and consents=consents and guiltyOfAssent=guilty, OF assms(1-3)])
  with assms(1,4) show ?thesis by blast
qed

lemma matthew_distinguishes_the_one_who_leads_from_the_one_who_tests_in_one_narrated_event:
  fixes spirit adversary :: "'a"
    and desert :: "'e"
    and leads tests :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "leads spirit desert \<and> tests adversary desert"
    "spirit \<noteq> adversary"
  shows "\<exists> a b e. leads a e \<and> tests b e \<and> a \<noteq> b"
  using assms by blast

lemma an_unobserved_encounter_cannot_be_exemplary_if_direct_observation_is_required_of_every_learner:
  fixes learner :: "'p"
    and sees formed :: "'p \<Rightarrow> bool"
  assumes "\<not> sees learner"
    "\<forall> p. formed p \<longrightarrow> sees p"
  shows "\<not> formed learner"
  using assms by blast

lemma a_report_can_form_a_hearer_who_did_not_see_the_temptation:
  fixes source hearer :: "'p"
    and trial :: "'k"
    and sees assents knows formed :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and trusts :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sees source trial \<and> trusts hearer source"
    "\<forall> p q k. trusts p q \<longrightarrow> sees q k \<longrightarrow> assents p k"
    "\<not> sees hearer trial"
    "\<forall> p k. knows p k \<longrightarrow> sees p k"
    "\<forall> p. assents p trial \<longrightarrow> formed p trial"
  shows "(formed hearer trial \<and> \<not> sees hearer trial) \<and> \<not> (\<forall> p. formed p trial \<longrightarrow> sees p trial)"
proof -
  have evidence: "(assents hearer trial \<and> \<not> knows hearer trial) \<and> (\<not> (\<forall> p. sees p trial) \<and> \<not> (\<forall> p. \<not> sees p trial))"
    by (rule the_witnesses_knowledge_and_the_hearers_faith_exclude_both_total_secrecy_and_universal_direct_sight[where witness=source and hearer=hearer and nativity=trial and sees=sees and assents=assents and knows=knows and trusts=trusts, OF assms(1-4)])
  with assms(3,5) show ?thesis by blast
qed

lemma treating_every_occasion_of_temptation_as_one_to_seek_produces_a_conflict_with_the_duty_to_avoid_an_occasion_of_sin:
  fixes harmful :: "'a"
    and occasion shouldSeek shouldAvoid :: "'a \<Rightarrow> bool"
  assumes "occasion harmful \<and> shouldAvoid harmful"
    "\<forall> a. shouldAvoid a \<longrightarrow> \<not> shouldSeek a"
  shows "\<not> (\<forall> a. occasion a \<longrightarrow> shouldSeek a)"
  using assms by blast

lemma the_envy_aroused_by_a_good_work_does_not_turn_it_into_an_evil_occasion_one_is_obliged_to_avoid:
  fixes goodWork peril :: "'a"
    and opposed nearSin avoid :: "'a \<Rightarrow> bool"
  assumes "opposed goodWork \<and> \<not> nearSin goodWork"
    "nearSin peril"
    "\<forall> a. avoid a \<longleftrightarrow> nearSin a"
  shows "(avoid peril \<and> \<not> avoid goodWork) \<and> \<not> (\<forall> a. opposed a \<longrightarrow> avoid a)"
  using assms by blast

lemma the_temple_episode_excludes_the_claim_that_every_trial_took_place_in_the_desert:
  fixes temple :: "'e"
    and trial inDesert :: "'e \<Rightarrow> bool"
  assumes "trial temple \<and> \<not> inDesert temple"
  shows "\<not> (\<forall> e. trial e \<longrightarrow> inDesert e)"
  using assms by blast

lemma marks_desert_scene_and_matthews_temple_scene_are_consistent_when_marks_location_is_nonexclusive:
  fixes desert temple :: "'e"
    and trial inDesert :: "'e \<Rightarrow> bool"
  assumes "trial desert \<and> inDesert desert"
    "trial temple \<and> \<not> inDesert temple"
  shows "(\<exists> e. trial e \<and> inDesert e) \<and> (\<exists> e. trial e \<and> \<not> inDesert e) \<and> \<not> (\<forall> e. trial e \<longrightarrow> inDesert e)"
  using assms by blast

lemma marks_report_supplies_a_desert_trial_and_a_duration_while_leaving_open_events_in_other_places:
  fixes desert :: "'e"
    and atDesert tried :: "'e \<Rightarrow> bool"
    and days :: "'e \<Rightarrow> nat"
  assumes "atDesert desert \<and> tried desert \<and> days desert = 40"
  shows "\<exists> e. atDesert e \<and> tried e \<and> days e = 40"
  using assms by blast

end
