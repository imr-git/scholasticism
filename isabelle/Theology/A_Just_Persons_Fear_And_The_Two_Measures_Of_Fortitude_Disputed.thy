theory A_Just_Persons_Fear_And_The_Two_Measures_Of_Fortitude_Disputed
  imports The_Order_Of_Fear_Consent_And_Choice_Under_Pressure_Disputed
begin

lemma the_proverb_about_the_confidence_of_the_just_yields_a_particular_case_of_praiseworthy_fearlessness:
  fixes calledFearless commendable sinful :: "'a \<Rightarrow> bool"
    and confidence :: "'a"
  assumes "calledFearless confidence \<and> commendable confidence"
    "\<forall> a. commendable a \<longrightarrow> \<not> sinful a"
  shows "\<not> (\<forall> a. calledFearless a \<longrightarrow> sinful a)"
  using assms by blast

lemma extending_the_warnings_of_matthew_and_isaiah_to_all_human_losses_requires_a_rule_of_comparison:
  fixes appropriatelyFeared :: "'g \<Rightarrow> bool"
    and greater lesser :: "'g"
  assumes "\<not> appropriatelyFeared greater"
    "appropriatelyFeared lesser \<longrightarrow> appropriatelyFeared greater"
  shows "\<not> appropriatelyFeared lesser"
  using assms by blast

lemma the_argument_from_love_assumes_that_the_heavenly_city_requires_complete_absence_of_love_for_temporal_goods:
  fixes lovesTemporal fearsTemporalLoss :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "\<not> lovesTemporal citizen"
    "\<forall> p. fearsTemporalLoss p \<longrightarrow> lovesTemporal p"
  shows "\<not> fearsTemporalLoss citizen"
  using assms by blast

lemma lukes_unjust_judge_supplies_a_counterexample_to_reading_all_absence_of_fear_as_virtuous:
  fixes disregardsGood lacksDueFear virtuousFearlessness :: "'a \<Rightarrow> bool"
    and attitude :: "'a"
  assumes "disregardsGood attitude"
    "\<forall> a. disregardsGood a \<longrightarrow> lacksDueFear a"
    "\<forall> a. virtuousFearlessness a \<longrightarrow> \<not> lacksDueFear a"
  shows "\<not> virtuousFearlessness attitude"
  by (rule absence_of_fear_can_reflect_a_defective_appreciation_of_a_good[where disregardsProperGood=disregardsGood and lacksDueFear=lacksDueFear]) (use assms in auto)+

lemma the_confidence_in_proverbs_and_the_fear_in_sirach_can_be_predicated_of_one_just_person:
  fixes resistsDisplacingFear possessesDueFear :: "'p \<Rightarrow> bool"
    and justPerson :: "'p"
  assumes "resistsDisplacingFear justPerson"
    "possessesDueFear justPerson"
  shows "\<not> (\<forall> p. resistsDisplacingFear p \<longrightarrow> \<not> possessesDueFear p)"
  using assms by blast

lemma concern_for_the_continuance_of_virtuous_activity_can_coexist_with_adherence_to_justice:
  fixes fearsInterruption abandonsJustice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "fearsInterruption person"
    "\<not> abandonsJustice person"
  shows "\<not> (\<forall> p. fearsInterruption p \<longrightarrow> abandonsJustice p)"
  using assms by blast

lemma the_same_temporal_good_can_assist_the_final_end_in_one_use_and_impede_it_in_another:
  fixes assistsEnd hindersEnd :: "'u \<Rightarrow> bool"
    and rightUse attachment :: "'u"
  assumes "assistsEnd rightUse"
    "hindersEnd attachment"
    "\<forall> u. hindersEnd u \<longrightarrow> \<not> assistsEnd u"
  shows "assistsEnd rightUse \<and> rightUse \<noteq> attachment"
  using assms by metis

lemma the_objection_judges_the_habit_by_the_outward_act_without_testing_its_rational_measure:
  fixes performsExteriorAct fromFortitude :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "performsExteriorAct response"
    "\<forall> a. performsExteriorAct a \<longrightarrow> fromFortitude a"
  shows "fromFortitude response"
  using assms by blast

lemma opposition_to_humility_in_the_cause_excludes_opposition_to_fortitude_only_under_an_exclusivity_rule:
  fixes opposesHumilityByCause opposesFortitudeInItself :: "'v \<Rightarrow> bool"
    and fearlessness :: "'v"
  assumes "opposesHumilityByCause fearlessness"
    "\<forall> v. opposesHumilityByCause v \<longrightarrow> \<not> opposesFortitudeInItself v"
  shows "\<not> opposesFortitudeInItself fearlessness"
  using assms by blast

lemma the_objection_assumes_there_is_just_one_pair_of_extremes_for_both_fear_and_daring:
  fixes opposed :: "'v \<Rightarrow> bool"
    and timidity rashness fearlessness :: "'v"
  assumes "\<forall> v. opposed v \<longrightarrow> v = timidity \<or> v = rashness"
    "fearlessness \<noteq> timidity \<and> fearlessness \<noteq> rashness"
  shows "\<not> opposed fearlessness"
  using assms by blast

lemma aristotles_deficient_fear_falls_outside_the_same_rational_measure_as_excessive_fear:
  fixes tooLittle tooMuch appropriate courageous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "tooLittle act \<or> tooMuch act"
    "\<forall> a. tooLittle a \<longrightarrow> \<not> appropriate a"
    "\<forall> a. tooMuch a \<longrightarrow> \<not> appropriate a"
    "\<forall> a. courageous a \<longrightarrow> appropriate a"
  shows "\<not> courageous act"
  by (rule insufficient_fear_and_excessive_fear_both_fall_outside_fortitude[where tooLittle=tooLittle and tooMuch=tooMuch and appropriate=appropriate]) (use assms in auto)+

lemma different_circumstances_can_require_different_measures_even_when_outward_endurance_looks_the_same:
  fixes due :: "'c \<Rightarrow> 'm"
    and first second :: "'c"
  assumes "due first \<noteq> due second"
  shows "\<not> (\<exists> m. due first = m \<and> due second = m)"
  by (rule the_person_relative_mean_can_vary) (use assms in auto)+

lemma a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes:
  fixes defectiveInMatter causedByPride directlyOpposesFortitude opposedToHumilityByCause :: "'v \<Rightarrow> bool"
    and vice :: "'v"
  assumes "defectiveInMatter vice"
    "causedByPride vice"
    "\<forall> v. defectiveInMatter v \<longrightarrow> directlyOpposesFortitude v"
    "\<forall> v. causedByPride v \<longrightarrow> opposedToHumilityByCause v"
  shows "directlyOpposesFortitude vice \<and> opposedToHumilityByCause vice"
  using assms by blast

lemma a_defect_of_fear_and_an_excess_of_daring_are_different_departures_from_two_measures:
  "(\<exists>f :: nat. \<exists>d :: nat. f < 1 \<and> d = 1) \<and> (\<exists>f :: nat. \<exists>d :: nat. f = 1 \<and> 1 < d)"
proof
  show "\<exists>f :: nat. \<exists>d :: nat. f < 1 \<and> d = 1" by (rule exI[where x=0], rule exI[where x=1]) simp
  show "\<exists>f :: nat. \<exists>d :: nat. f = 1 \<and> 1 < d" by (rule exI[where x=1], rule exI[where x=2]) simp
qed

end
