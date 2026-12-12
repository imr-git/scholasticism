theory Aquinas_TheOrderOfLoveChoiceAndDirection
  imports Aquinas_PermissionOfFaultAndTheGroundOfPenalty
begin

lemma the_solar_analogy_gives_every_recipient_the_same_good_only_under_an_added_uniformity_premise:
  fixes glory :: "'kind"
    and receptive shares :: "'person \<Rightarrow> bool"
    and gift :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. receptive x \<longrightarrow> shares x"
    "\<forall> x. shares x \<longrightarrow> gift x glory"
  shows "\<forall> x y. receptive x \<longrightarrow> receptive y \<longrightarrow> (gift x glory \<longleftrightarrow> gift y glory)"
  using assms by auto

lemma a_future_recipient_supplies_a_counterexample_if_election_requires_an_existing_object:
  fixes futurePerson :: "'kind"
    and predestined chosen existing :: "'kind \<Rightarrow> bool"
  assumes "predestined futurePerson"
    "\<not> existing futurePerson"
    "\<forall> x. chosen x \<longrightarrow> existing x"
  shows "\<exists> x. predestined x \<and> \<not> chosen x"
  using assms by auto

lemma universal_saving_will_excludes_selection_only_if_every_instance_determines_the_conferred_good:
  fixes wishes receives :: "'kind \<Rightarrow> bool"
    and selection :: "bool"
  assumes "\<forall> x. wishes x"
    "\<forall> x. wishes x \<longrightarrow> receives x"
    "selection \<longrightarrow> (\<exists> x. \<not> receives x)"
  shows "\<not> selection"
  using assms by auto

lemma the_pronouns_in_ephesians_identify_those_called_chosen_before_the_world:
  fixes person :: "'kind"
    and addressed chosenBefore ordainedToAdoption :: "'kind \<Rightarrow> bool"
  assumes "addressed person"
    "\<forall> x. addressed x \<longrightarrow> chosenBefore x"
    "\<forall> x. addressed x \<longrightarrow> ordainedToAdoption x"
  shows "\<exists> x. chosenBefore x \<and> ordainedToAdoption x"
  using assms by auto

lemma directing_someone_to_glory_presupposes_both_willing_that_good_and_distinguishing_its_recipient:
  fixes recipient :: "'kind"
    and predestined aimed chosen loved :: "'kind \<Rightarrow> bool"
  assumes "predestined recipient"
    "\<forall> x. predestined x \<longrightarrow> aimed x"
    "\<forall> x. aimed x \<longrightarrow> chosen x"
    "\<forall> x. chosen x \<longrightarrow> loved x"
  shows "(chosen recipient \<and> loved recipient) \<and> \<not> (\<exists> x. predestined x \<and> \<not> loved x)"
  using predestination_presupposes_election_and_love[where predestined=predestined and intendedForGlory=aimed and chosen=chosen and loved=loved, OF assms(2-4)] assms(1) by blast

lemma the_explanatory_direction_of_divine_love_does_not_reverse_to_make_the_created_good_a_motive:
  fixes appraisal affection love gift :: "'kind"
    and explains :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains appraisal affection"
    "explains love gift"
    "\<forall> x y. explains x y \<longrightarrow> \<not> explains y x"
  shows "explains appraisal affection \<and> explains love gift \<and> \<not> explains gift love \<and> love \<noteq> gift"
  proof -
  have h: "explains appraisal affection \<and> explains love gift \<and> \<not> explains gift love" by (rule human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows[OF assms])
  have d: "love \<noteq> gift" using h by auto
  show ?thesis using h d by blast
qed

lemma every_creature_can_share_some_good_without_every_creature_receiving_this_good:
  fixes first other :: "'person"
    and special :: "'kind"
    and given :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. (\<exists> g. given x g)"
    "given first special"
    "\<not> given other special"
  shows "(\<exists> g. given other g \<and> g \<noteq> special) \<and> first \<noteq> other"
  proof -
  obtain g where g: "given other g" using assms(1) by blast
  have d: "g \<noteq> special" using g assms(3) by auto
  have e: "first \<noteq> other" using assms(2,3) by auto
  show ?thesis using g d e by blast
qed

lemma the_future_recipient_can_be_chosen_without_a_preexisting_merit_or_an_error_about_who_will_exist:
  fixes recipient :: "'kind"
    and chosen known existing sharesDivinity created earned :: "'kind \<Rightarrow> bool"
  assumes "chosen recipient"
    "\<forall> x. chosen x \<longrightarrow> known x"
    "\<forall> x. chosen x \<longrightarrow> \<not> existing x"
    "\<forall> x. sharesDivinity x \<longrightarrow> existing x"
    "\<forall> x. chosen x \<longrightarrow> created x"
    "\<forall> x. earned x \<longrightarrow> existing x"
  shows "(known recipient \<and> created recipient \<and> \<not> sharesDivinity recipient) \<and> \<not> earned recipient"
  using the_two_referents_of_own_nature_leave_precreational_election_intact[where elect=recipient and planned=chosen and presentBefore=known and existsBefore=existing and sharesDivineNature=sharesDivinity and createdLater=created, OF assms(1-5)] assms(6) by blast

lemma willing_salvation_under_an_antecedent_consideration_need_not_amount_to_the_same_consequent_choice:
  fixes antecedent consequent :: "'kind"
    and favors judges :: "'kind \<Rightarrow> bool"
  assumes "favors antecedent"
    "judges consequent"
    "\<forall> x. judges x \<longrightarrow> \<not> favors x"
  shows "antecedent \<noteq> consequent \<and> \<not> (favors antecedent \<longrightarrow> favors consequent)"
  using consideration_of_an_individual_as_human_differs_from_considering_the_same_person_with_all_particular_circumstances[where humanConsideration=antecedent and fullCircumstances=consequent and lifeFavored=favors and sentenceWilled=judges, OF assms] assms(1) by blast

end
