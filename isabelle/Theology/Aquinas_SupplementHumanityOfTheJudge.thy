theory Aquinas_SupplementHumanityOfTheJudge
  imports Aquinas_SupplementExaminationAndRecompense
begin

lemma the_creators_title_to_jurisdiction_excludes_judgment_in_human_form_only_if_it_exhausts_all_titles:
  fixes humanity divinity :: "'kind"
    and creates judges :: "'kind \<Rightarrow> bool"
  assumes "creates divinity"
    "\<not> creates humanity"
    "\<forall> k. judges k \<longrightarrow> creates k"
  shows "creates divinity \<and> \<not> judges humanity"
  using assms by auto

lemma sirachs_requirement_of_invincible_judicial_power_rules_out_human_judgment_only_if_the_required_power_must_be_intrinsic:
  fixes naturalPower receivedPower judgesAsHuman :: "bool"
  assumes "\<not> naturalPower"
    "judgesAsHuman \<longrightarrow> naturalPower \<or> receivedPower"
    "\<not> receivedPower"
  shows "\<not> judgesAsHuman"
  using assms by auto

lemma equal_honour_from_judicial_power_excludes_human_form_only_if_the_nature_of_its_exercise_exhausts_its_ground:
  fixes humanExercise humanAloneGroundsHonour equalHonour :: "bool"
  assumes "equalHonour"
    "\<not> humanAloneGroundsHonour"
    "humanExercise \<longrightarrow> equalHonour \<longrightarrow> humanAloneGroundsHonour"
  shows "\<not> humanExercise"
  using assms by auto

lemma daniels_ancient_of_days_supports_eternal_jurisdiction_but_excludes_temporal_exercise_only_under_an_exclusive_reading:
  fixes eternalAuthority humanExercise :: "bool"
  assumes "eternalAuthority"
    "eternalAuthority \<longrightarrow> \<not> humanExercise"
  shows "eternalAuthority \<and> \<not> humanExercise"
  using assms by auto

lemma a_partition_of_bodily_and_spiritual_effects_would_privilege_the_divine_mode_only_if_the_partition_were_exclusive:
  fixes soul :: "'kind"
    and atIssue bodilyInstrument :: "'kind \<Rightarrow> bool"
  assumes "atIssue soul"
    "\<forall> x. atIssue x \<longrightarrow> \<not> bodilyInstrument x"
  shows "\<not> bodilyInstrument soul"
  using assms by auto

lemma john_connects_the_conferred_judicial_office_with_the_title_son_of_man:
  fixes christ :: "'person"
    and sonOfMan entrusted humanOffice :: "'person \<Rightarrow> bool"
  assumes "sonOfMan christ \<and> entrusted christ"
    "\<forall> p. sonOfMan p \<longrightarrow> entrusted p \<longrightarrow> humanOffice p"
  shows "humanOffice christ"
  using assms by auto

lemma the_gloss_on_job_connects_the_unjustly_tried_humanity_with_the_office_of_judging_justly:
  fixes human :: "'kind"
    and triedByPilate receivesOffice judgesJustly :: "'kind \<Rightarrow> bool"
  assumes "triedByPilate human"
    "\<forall> n. triedByPilate n \<longrightarrow> receivesOffice n"
    "\<forall> n. receivesOffice n \<longrightarrow> judgesJustly n"
  shows "judgesJustly human"
  using assms by auto

lemma the_public_lawgiver_has_judicial_competence_under_the_contrarys_principle_linking_law_and_judgment:
  fixes human :: "'kind"
    and gaveLaw judgesUnderLaw :: "'kind \<Rightarrow> bool"
  assumes "gaveLaw human"
    "\<forall> n. gaveLaw n \<longrightarrow> judgesUnderLaw n"
  shows "judgesUnderLaw human"
  using assms by auto

lemma creation_and_redemption_ground_distinct_judicial_titles_and_redemption_supplies_the_title_relevant_to_admission:
  fixes christ :: "'person"
    and creates redeems naturalLord redemptiveLord judgesAdmission :: "'person \<Rightarrow> bool"
  assumes "creates christ \<and> redeems christ"
    "\<forall> p. creates p \<longrightarrow> naturalLord p"
    "\<forall> p. redeems p \<longrightarrow> redemptiveLord p"
    "\<forall> p. redemptiveLord p \<longrightarrow> judgesAdmission p"
  shows "naturalLord christ \<and> redemptiveLord christ \<and> judgesAdmission christ"
  using assms by auto

lemma the_scope_of_the_redemptive_title_extends_to_what_shares_in_the_repair_of_humanity_under_the_texts_rule:
  fixes humanRestored :: "bool"
    and sharesRepair subjectToTitle :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. humanRestored \<longrightarrow> sharesRepair k"
    "humanRestored"
    "\<forall> k. sharesRepair k \<longrightarrow> subjectToTitle k"
  shows "\<forall> k. subjectToTitle k"
  using assms by auto

lemma an_acquired_title_to_judge_can_coexist_with_an_authority_possessed_on_a_prior_ground:
  fixes christ :: "'person"
    and priorTitle meritsOffice holdsOffice :: "'person \<Rightarrow> bool"
  assumes "priorTitle christ"
    "meritsOffice christ"
    "\<forall> p. meritsOffice p \<longrightarrow> holdsOffice p"
  shows "priorTitle christ \<and> holdsOffice christ"
  using justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title[where christ=christ and entitledByUnion=priorTitle and meritsOffice=meritsOffice and possessesOffice=holdsOffice] assms by blast

lemma power_received_in_the_human_nature_meets_the_judicial_requirement_without_arising_from_the_species_alone:
  fixes human :: "'kind"
    and intrinsic received adequate :: "'kind \<Rightarrow> bool"
  assumes "\<not> intrinsic human"
    "received human"
    "\<forall> n. received n \<longrightarrow> adequate n"
  shows "adequate human \<and> \<not> (\<forall> n. adequate n \<longrightarrow> intrinsic n)"
  using assms by auto

lemma a_redemptive_act_in_humanity_can_indicate_divinity_under_the_claim_that_a_mere_human_could_not_suffice:
  fixes christ :: "'person"
    and redeemsHumanly divine receivesEqualHonour :: "'person \<Rightarrow> bool"
  assumes "redeemsHumanly christ"
    "\<forall> p. redeemsHumanly p \<longrightarrow> divine p"
    "\<forall> p. divine p \<longrightarrow> receivesEqualHonour p"
  shows "divine christ \<and> receivesEqualHonour christ"
  using assms by auto

lemma two_figures_in_daniels_vision_allow_the_eternal_origin_and_the_conferred_human_office_to_be_read_together:
  fixes ancient human :: "'kind"
    and represented hasTemporalOffice :: "'kind \<Rightarrow> bool"
  assumes "represented ancient \<and> \<not> hasTemporalOffice ancient"
    "represented human \<and> hasTemporalOffice human"
  shows "ancient \<noteq> human \<and> \<not> (\<forall> n. represented n \<longrightarrow> \<not> hasTemporalOffice n)"
  using assms by auto

lemma a_spiritual_effect_of_the_passion_excludes_an_exhaustive_division_of_flesh_from_spiritual_effects:
  fixes conscience :: "'kind"
    and spiritual viaPassion :: "'kind \<Rightarrow> bool"
  assumes "spiritual conscience \<and> viaPassion conscience"
  shows "\<not> (\<forall> e. spiritual e \<longrightarrow> \<not> viaPassion e)"
  using assms by auto

end
