theory Aquinas_BrightnessInTheHomilyAndTheHabitsWhoseOccasionsWereAbsent
  imports Aquinas_LoveAndJoyWithoutFearAndTheRuleOfReasonOverThePassions Lombard_Avoidability_And_Original_Virtue_Arguments
begin

lemma a_temperate_exercise_of_appetite_can_take_place_without_an_excess_that_needs_to_be_repressed:
  fixes desire :: "'act"
    and measured excessive governed :: "'act \<Rightarrow> bool"
  assumes "measured desire \<and> governed desire"
    "\<forall> a. measured a \<longrightarrow> \<not> excessive a"
  shows "(governed desire \<and> \<not> excessive desire) \<and> \<not> (\<forall> a. governed a \<longrightarrow> excessive a)"
  using assms by blast

lemma the_absence_of_fear_removes_one_occasion_for_fortitude_without_removing_hope_as_another:
  fixes fear hope :: "'passion"
    and present governedByFortitude :: "'passion \<Rightarrow> bool"
  assumes "\<not> present fear \<and> present hope"
    "governedByFortitude fear \<and> governedByFortitude hope"
  shows "(\<exists> p. governedByFortitude p \<and> \<not> present p) \<and> (\<exists> p. governedByFortitude p \<and> present p) \<and> fear \<noteq> hope"
  using assms by blast

lemma the_absence_of_a_past_fault_or_of_anothers_misery_removes_the_immediate_occasion_for_penitence_or_mercy:
  fixes first :: "'state"
    and pastFault misery penitent mercifulSorrow :: "'state \<Rightarrow> bool"
  assumes "\<not> pastFault first \<and> \<not> misery first"
    "\<forall> s. penitent s \<longrightarrow> pastFault s"
    "\<forall> s. mercifulSorrow s \<longrightarrow> misery s"
  shows "\<not> penitent first \<and> \<not> mercifulSorrow first"
  using assms by blast

lemma the_later_fault_excludes_uninterrupted_perseverance_without_settling_whether_adam_previously_chose_to_persevere:
  fixes first later :: "'stage"
    and inGood choosesToStay :: "'stage \<Rightarrow> bool"
  assumes "inGood first \<and> choosesToStay first \<and> \<not> inGood later"
  shows "(inGood first \<and> choosesToStay first) \<and> \<not> (\<forall> t. inGood t) \<and> first \<noteq> later"
  using assms by blast

lemma knowledge_through_a_created_effect_can_leave_room_for_faith_without_the_distraction_that_comes_after_the_fall:
  fixes first :: "'state"
    and mirror needsDemonstration limited distracted :: "'state \<Rightarrow> bool"
  assumes "mirror first \<and> \<not> needsDemonstration first"
    "limited first \<and> \<not> distracted first"
  shows "(mirror first \<and> limited first) \<and> \<not> (\<forall> t. limited t \<longrightarrow> distracted t)"
  using the_absence_of_a_demonstrative_middle_does_not_eliminate_the_mirror_in_which_one_sees_or_the_finitude_of_the_effect[where innocence=first and knowsInEffect=mirror and needsDemonstration=needsDemonstration and finiteLight=limited and distracted=distracted, OF assms] by blast

lemma the_printed_word_brightness_leaves_charity_out_of_the_summa_quotation_even_though_the_full_sermon_names_it:
  fixes chastity temperance charity brightness :: "'quality"
    and master summa :: "'quality \<Rightarrow> bool"
  assumes "\<forall> x. master x \<longleftrightarrow> (x = chastity \<or> x = temperance \<or> x = charity)"
    "\<forall> x. summa x \<longleftrightarrow> (x = chastity \<or> x = temperance \<or> x = brightness)"
    "charity \<noteq> chastity"
    "charity \<noteq> temperance"
    "charity \<noteq> brightness"
  shows "(summa chastity \<and> summa temperance \<and> summa brightness) \<and> (master charity \<and> \<not> summa charity) \<and> \<not> (\<forall> x. master x \<longrightarrow> summa x)"
  using the_homily_as_quoted_in_the_two_scholastic_works_identifies_two_virtues_in_common_but_only_one_quotation_explicitly_names_charity[where chastity=chastity and temperance=temperance and charity=charity and brightness=brightness and lombard=master and aquinas=summa, OF assms] by blast

lemma the_disposition_to_repent_and_to_relieve_misery_can_be_present_before_either_occasion_exists:
  fixes first :: "'state"
    and inclinedToRepent sin repents inclinedToHelp misery relieves :: "'state \<Rightarrow> bool"
  assumes "inclinedToRepent first \<and> inclinedToHelp first"
    "\<not> sin first \<and> \<not> misery first"
    "\<forall> s. repents s \<longrightarrow> sin s"
    "\<forall> s. relieves s \<longrightarrow> misery s"
  shows "(inclinedToRepent first \<and> \<not> repents first) \<and> (inclinedToHelp first \<and> \<not> relieves first)"
  using a_conditional_virtue_can_be_present_without_its_exercise[where virtuous=first and disposedToRepent=inclinedToRepent and hasSinned=sin and repents=repents] assms by blast

lemma aristotles_conditional_shame_of_a_good_person_prescribes_a_response_without_requiring_a_disgraceful_deed:
  fixes original hypothetical :: "'situation"
    and disgrace ashamed :: "'situation \<Rightarrow> bool"
  assumes "\<not> disgrace original \<and> disgrace hypothetical"
    "\<forall> s. disgrace s \<longrightarrow> ashamed s"
    "\<forall> s. ashamed s \<longrightarrow> disgrace s"
  shows "(\<not> ashamed original \<and> ashamed hypothetical) \<and> original \<noteq> hypothetical \<and> (\<forall> s. disgrace s \<longrightarrow> ashamed s)"
  using assms by blast

lemma the_proper_work_of_temperance_is_moderation_even_when_there_is_no_excess_to_correct:
  fixes delight :: "'passion"
    and ordered excessive governed corrected :: "'passion \<Rightarrow> bool"
  assumes "ordered delight \<and> \<not> excessive delight"
    "\<forall> x. ordered x \<longrightarrow> governed x"
    "\<forall> x. corrected x \<longrightarrow> excessive x"
  shows "(governed delight \<and> \<not> corrected delight) \<and> \<not> (\<forall> p. governed p \<longrightarrow> corrected p)"
  using assms by blast

lemma one_can_oppose_the_demons_malice_without_undergoing_the_evil_of_sorrow_oneself:
  fixes adam demon :: "'person"
    and suffersMalice opposesMalice :: "'person \<Rightarrow> bool"
  assumes "opposesMalice adam \<and> \<not> suffersMalice adam"
    "suffersMalice demon"
  shows "(opposesMalice adam \<and> adam \<noteq> demon) \<and> \<not> (\<forall> x. opposesMalice x \<longrightarrow> suffersMalice x)"
  using assms by blast

lemma the_third_reply_inherits_the_habit_of_penitence_with_the_absence_of_its_actual_exercise:
  fixes first :: "'state"
    and inclined sin repents helps misery relieves :: "'state \<Rightarrow> bool"
  assumes "inclined first \<and> helps first"
    "\<not> sin first \<and> \<not> misery first"
    "\<forall> s. repents s \<longrightarrow> sin s"
    "\<forall> s. relieves s \<longrightarrow> misery s"
  shows "\<not> (\<forall> s. inclined s \<longrightarrow> repents s) \<and> \<not> (\<forall> s. helps s \<longrightarrow> relieves s)"
  using the_disposition_to_repent_and_to_relieve_misery_can_be_present_before_either_occasion_exists[where first=first and inclinedToRepent=inclined and sin=sin and repents=repents and inclinedToHelp=helps and misery=misery and relieves=relieves, OF assms] by blast

lemma a_settled_choice_of_perseverance_and_the_complete_history_of_uninterrupted_goodness_have_distinct_truth_conditions:
  fixes early late :: "'stage"
    and habitual inGood :: "'stage \<Rightarrow> bool"
  assumes "habitual early \<and> inGood early"
    "\<not> inGood late"
  shows "(habitual early \<and> inGood early) \<and> (\<not> (\<forall> t. inGood t)) \<and> early \<noteq> late"
  using assms by blast

lemma the_absence_of_final_vision_leaves_the_object_of_faith_unseen_and_the_good_at_which_hope_aims_unpossessed:
  fixes adam :: "'person"
    and sees fixed falls possessesEnd faith hope :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. sees x \<longrightarrow> fixed x"
    "\<forall> x. fixed x \<longrightarrow> \<not> falls x"
    "falls adam"
    "\<not> possessesEnd adam"
    "(\<forall> x. \<not> sees x \<longrightarrow> x = adam \<longrightarrow> faith x) \<and> (\<forall> x. \<not> possessesEnd x \<longrightarrow> x = adam \<longrightarrow> hope x)"
  shows "(\<not> sees adam \<and> faith adam) \<and> (\<not> possessesEnd adam \<and> hope adam)"
  using the_original_possibility_of_falling_excludes_ordinary_beatific_vision[where adam=adam and seesEssence=sees and cannotTurn=fixed and falls=falls, OF assms(1,2,3)] assms(4,5) by blast

lemma the_loss_of_charity_in_the_homily_supplies_the_earlier_commentarys_argument_for_grace_before_the_fall:
  fixes first fallen :: "'phase"
    and chastity temperance charity immortality :: "'gift"
    and lost :: "'gift \<Rightarrow> bool"
    and bears :: "'phase \<Rightarrow> 'gift \<Rightarrow> bool"
    and grace :: "'phase \<Rightarrow> bool"
  assumes "lost chastity"
    "lost temperance"
    "lost charity"
    "lost immortality"
    "\<forall> g. lost g \<longrightarrow> (bears first g \<and> \<not> bears fallen g)"
    "\<forall> s. bears s charity \<longrightarrow> grace s"
  shows "(bears first charity \<and> grace first) \<and> \<not> bears fallen charity \<and> first \<noteq> fallen"
  using the_sermons_account_of_stripping_adam_distinguishes_original_possession_of_the_named_gifts_from_their_loss[where first=first and fallen=fallen and chastity=chastity and temperance=temperance and charity=charity and immortality=immortality and lost=lost and has=bears, OF assms(1,2,3,4,5)] assms(6) by blast

end
