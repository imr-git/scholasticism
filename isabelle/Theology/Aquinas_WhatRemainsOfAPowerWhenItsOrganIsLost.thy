theory Aquinas_WhatRemainsOfAPowerWhenItsOrganIsLost
  imports Aquinas_OnePowerAsTheEndOrPreparationOfAnother Aquinas_SupplementSensationAndAffliction Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma the_list_of_powers_carried_away_would_include_actual_sensation_if_every_item_were_retained_in_the_same_actual_mode:
  fixes sense intellect :: "'kind"
    and listed carried actual :: "'kind \<Rightarrow> bool"
  assumes "listed sense \<and> listed intellect"
    "\<forall> p. listed p \<longrightarrow> carried p"
    "\<forall> p. carried p \<longrightarrow> actual p"
  shows "(actual sense \<and> actual intellect) \<and> (\<forall> p. listed p \<longrightarrow> actual p)"
  using assms by blast

lemma permanence_of_a_property_yields_permanence_of_sense_in_the_soul_only_if_that_is_its_own_subject:
  fixes soul :: "'person"
    and vision :: "'kind"
    and survives :: "'person \<Rightarrow> bool"
    and belongs remains :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "survives soul"
    "belongs vision soul"
    "\<forall> p x. belongs p x \<longrightarrow> survives x \<longrightarrow> remains p x"
  shows "remains vision soul \<and> (\<exists> p. belongs p soul \<and> remains p soul)"
  using assms by blast

lemma restored_vision_with_a_young_eye_excludes_irreversible_loss_before_death_but_needs_an_extra_premise_to_reach_survival_after_death:
  fixes aged repaired separated :: "'kind"
    and works alive survives :: "'kind \<Rightarrow> bool"
  assumes "alive aged \<and> \<not> works aged"
    "alive repaired \<and> works repaired"
    "(\<exists> x. alive x \<and> works x) \<longrightarrow> survives separated"
  shows "(aged \<noteq> repaired \<and> works repaired) \<and> survives separated"
  using assms by metis

lemma abrahams_instruction_to_remember_requires_a_sensory_faculty_only_if_every_remembrance_uses_sensory_memory:
  fixes richMan :: "'kind"
    and remembers sensoryMemory :: "'kind \<Rightarrow> bool"
    and allSensory :: "bool"
  assumes "remembers richMan"
    "\<forall> s. remembers s \<longrightarrow> sensoryMemory s"
    "sensoryMemory richMan \<longrightarrow> allSensory"
  shows "sensoryMemory richMan \<and> allSensory"
  using assms by blast

lemma the_sorrow_and_joy_of_separated_souls_require_sensory_appetite_only_if_no_other_appetite_can_account_for_them:
  fixes rewarded punished :: "'kind"
    and joy sorrow sensory :: "'kind \<Rightarrow> bool"
  assumes "joy rewarded \<and> sorrow punished"
    "\<forall> x. joy x \<or> sorrow x \<longrightarrow> sensory x"
  shows "sensory rewarded \<and> sensory punished"
  using assms by blast

lemma a_bodily_likeness_in_a_dream_and_after_death_does_not_alone_preserve_the_mode_of_imaginative_perception:
  fixes dream separated :: "'kind"
    and image organic :: "'kind \<Rightarrow> bool"
  assumes "image dream \<and> image separated"
    "organic dream \<and> \<not> organic separated"
  shows "(image separated \<and> \<not> organic separated) \<and> dream \<noteq> separated \<and> \<not> (\<forall> t. image t \<longrightarrow> organic t)"
  proof -
  note h = an_image_seen_in_sleep_is_a_counterpart_for_separated_knowledge_only_if_the_analogy_preserves_its_mode_of_cognition[where dream=dream and separate=separated and likenessPresent=image and usesOrganicImagination=organic, OF assms]
  show ?thesis using h assms by blast
qed

lemma the_bodys_need_for_the_soul_to_exercise_sense_and_the_souls_retention_of_reason_have_asymmetric_consequences:
  fixes death :: "'kind"
    and joined bodilySensing reason :: "'kind \<Rightarrow> bool"
  assumes "\<not> joined death"
    "\<forall> t. bodilySensing t \<longrightarrow> joined t"
    "reason death"
  shows "(reason death \<and> \<not> bodilySensing death) \<and> \<not> (\<forall> t. reason t \<longrightarrow> bodilySensing t)"
  using assms by blast

lemma the_retention_of_an_awareness_named_sensus_need_not_entail_the_exercise_of_every_bodily_sense:
  fixes separated :: "'kind"
    and awareness rational bodilySensing :: "'kind \<Rightarrow> bool"
  assumes "awareness separated \<and> rational separated"
    "\<not> bodilySensing separated"
  shows "(awareness separated \<and> rational separated) \<and> \<not> (\<forall> s. awareness s \<longrightarrow> bodilySensing s)"
  using assms by blast

lemma sensory_power_can_remain_in_its_root_after_the_loss_of_its_subject_without_an_actual_exercise:
  fixes vision :: "'kind"
    and compound soul :: "'person"
    and subjectOf rootOf :: "'kind \<Rightarrow> 'person"
    and survives :: "'person \<Rightarrow> bool"
    and actual rooted exercise :: "'kind \<Rightarrow> bool"
  assumes "subjectOf vision = compound"
    "rootOf vision = soul"
    "\<not> survives compound"
    "survives soul"
    "\<forall> p. actual p \<longrightarrow> survives (subjectOf p)"
    "\<forall> p. survives (rootOf p) \<longrightarrow> rooted p"
    "\<forall> p. exercise p \<longrightarrow> actual p"
  shows "(\<not> actual vision \<and> rooted vision \<and> \<not> exercise vision) \<and> \<not> (\<forall> p. rooted p \<longrightarrow> actual p)"
  proof -
  note h = a_sensory_power_remains_in_its_root_after_separation[where vision=vision and compound=compound and soul=soul and subjectOf=subjectOf and rootOf=rootOf and survives=survives and actualPower=actual and virtualPower=rooted, OF assms(1-6)]
  show ?thesis using h assms by blast
qed

lemma a_surviving_intellective_subject_retains_its_proper_powers_without_retaining_the_powers_of_the_destroyed_composite_in_the_same_way:
  fixes soul body :: "'person"
    and intellect will sight :: "'kind"
    and subjectOf :: "'kind \<Rightarrow> 'person"
    and survives :: "'person \<Rightarrow> bool"
    and natural actual :: "'kind \<Rightarrow> bool"
  assumes "natural intellect \<and> natural will"
    "subjectOf intellect = soul \<and> subjectOf will = soul"
    "subjectOf sight = body"
    "survives soul \<and> \<not> survives body"
    "\<forall> p. natural p \<longrightarrow> survives (subjectOf p) \<longrightarrow> actual p"
    "\<forall> p. actual p \<longrightarrow> survives (subjectOf p)"
  shows "(actual intellect \<and> actual will) \<and> \<not> actual sight"
  using assms by metis

lemma an_unaccepted_authority_and_the_distinction_of_retention_in_a_root_leave_actual_retention_unestablished:
  fixes catalogue :: "'kind"
    and attests authoritative supportsActual supportsRoot :: "'kind \<Rightarrow> bool"
  assumes "attests catalogue \<and> supportsRoot catalogue"
    "\<not> authoritative catalogue"
    "\<forall> x. supportsActual x \<longrightarrow> authoritative x"
  shows "(attests catalogue \<and> supportsRoot catalogue \<and> \<not> supportsActual catalogue) \<and> \<not> (\<forall> x. attests x \<longrightarrow> supportsActual x)"
  using assms by blast

lemma inseparability_from_the_proper_subject_does_not_transfer_a_property_to_the_surviving_source:
  fixes composite soul :: "'person"
    and sight :: "'kind"
    and subject source :: "'kind \<Rightarrow> 'person"
    and survives :: "'person \<Rightarrow> bool"
  assumes "subject sight = composite"
    "source sight = soul"
    "\<not> survives composite \<and> survives soul"
  shows "(survives (source sight) \<and> \<not> survives (subject sight)) \<and> subject sight \<noteq> source sight"
  using assms by metis

lemma decline_in_bodily_performance_need_not_measure_a_decline_in_the_surviving_root_of_sight:
  fixes aged young :: "'person"
    and root :: "'person \<Rightarrow> 'kind"
    and strength :: "'person \<Rightarrow> nat"
  assumes "root aged = root young"
    "strength aged < strength young"
  shows "(root aged = root young \<and> strength aged \<noteq> strength young) \<and> \<not> (\<forall> x y. root x = root y \<longrightarrow> strength x = strength y)"
  using assms by (metis less_irrefl)

lemma intellectual_retention_can_extend_to_what_is_present_as_well_as_to_a_past_good_recalled_in_luke:
  fixes present pastGood :: "'kind"
    and intellectual pastAsPast :: "'kind \<Rightarrow> bool"
  assumes "intellectual present \<and> \<not> pastAsPast present"
    "intellectual pastGood \<and> pastAsPast pastGood"
  shows "(intellectual pastGood \<and> pastAsPast pastGood) \<and> present \<noteq> pastGood \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> pastAsPast x)"
  proof -
  note h = an_intellectual_memory_extending_to_present_things_cannot_be_identified_with_sensory_memory_of_the_past_as_past[where present=present and intellectuallyRetained=intellectual and pastAsPast=pastAsPast, OF assms(1)]
  show ?thesis using h assms by metis
qed

lemma joy_in_an_act_of_will_can_be_affirmed_without_a_sensory_passion_in_a_bodily_organ:
  fixes blessed :: "'kind"
    and joy movement passion :: "'kind \<Rightarrow> bool"
  assumes "joy blessed \<and> \<not> movement blessed"
    "\<forall> x. passion x \<longrightarrow> movement x"
  shows "(joy blessed \<and> \<not> passion blessed) \<and> \<not> (\<forall> x. joy x \<longrightarrow> passion x)"
  proof -
  note h = an_act_of_will_can_ground_joy_without_the_motion_of_the_heart_required_for_a_sensory_passion[where act=blessed and willingJoy=joy and movedHeart=movement and sensoryPassion=passion, OF assms]
  show ?thesis using h by blast
qed

lemma a_retraction_about_the_location_of_the_underworld_does_not_by_itself_withdraw_the_distinct_analogy_of_postmortem_imagery:
  fixes location imagery :: "'kind"
    and mentionedAsWithdrawal openInquiry :: "'kind \<Rightarrow> bool"
  assumes "mentionedAsWithdrawal location \<and> \<not> mentionedAsWithdrawal imagery"
    "openInquiry imagery"
  shows "(mentionedAsWithdrawal location \<and> openInquiry imagery \<and> \<not> mentionedAsWithdrawal imagery) \<and> location \<noteq> imagery \<and> \<not> (\<forall> x. openInquiry x \<longrightarrow> mentionedAsWithdrawal x)"
  using assms by metis

lemma the_contrast_of_lazarus_and_the_rich_man_can_be_certain_while_a_bodily_reading_of_the_vision_remains_open:
  fixes dreamer :: "'kind"
    and richMan lazarus :: "'person"
    and seems image body :: "'kind \<Rightarrow> bool"
    and inPain atRest :: "'person \<Rightarrow> bool"
  assumes "seems dreamer"
    "\<forall> x. seems x \<longrightarrow> image x"
    "\<not> body dreamer"
    "inPain richMan"
    "atRest lazarus"
  shows "(inPain richMan \<and> atRest lazarus) \<and> image dreamer \<and> \<not> (\<forall> x. image x \<longrightarrow> body x)"
  proof -
  note h = the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images[where dreamingSoul=dreamer and richMan=richMan and lazarus=lazarus and appearsToWalk=seems and bodyLikeness=image and isBody=body and inPain=inPain and atRest=atRest, OF assms]
  show ?thesis using h assms by blast
qed

end
