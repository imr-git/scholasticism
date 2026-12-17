theory The_End_Of_Courage_Its_Delight_And_The_Evidence_Of_Habit_Disputed
  imports Degrees_Of_Difficulty_And_The_Priority_Of_Endurance_Disputed
begin

lemma an_already_present_habit_cannot_be_the_same_as_a_subsequently_produced_end_of_its_exercise:
  fixes habitTime actTime endTime :: "nat"
  assumes "habitTime < actTime"
    "actTime \<le> endTime"
  shows "habitTime \<noteq> endTime"
  using assms by arith

lemma augustines_ordering_of_the_virtues_to_happiness_denies_that_the_habit_alone_is_the_final_end:
  fixes virtue lovedForBeatitude refersToBeatitude :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "virtue courage"
    "\<forall> v. virtue v \<longrightarrow> lovedForBeatitude v"
    "\<forall> v. lovedForBeatitude v \<longrightarrow> refersToBeatitude v"
  shows "refersToBeatitude courage"
  using assms by blast

lemma endurance_for_god_does_not_make_the_habit_of_fortitude_identical_with_its_ultimate_end:
  fixes final :: "'e \<Rightarrow> bool"
    and god habit :: "'e"
  assumes "final god"
    "habit \<noteq> god"
    "\<forall> a b. final a \<longrightarrow> final b \<longrightarrow> a = b"
  shows "\<not> final habit"
  using assms by blast

lemma the_good_of_the_courageous_act_can_be_its_proximate_end_while_beatitude_remains_a_further_end:
  fixes proximateEnd finalEnd :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and expression beatitude :: "'e"
  assumes "proximateEnd act expression"
    "finalEnd act beatitude"
    "expression \<noteq> beatitude"
  shows "\<exists> a x y. proximateEnd a x \<and> finalEnd a y \<and> x \<noteq> y"
  by (rule a_proximate_virtuous_end_is_compatible_with_a_further_end_in_beatitude[where deed=act and fitness=expression and beatitude=beatitude]) (use assms in auto)+

lemma the_proximate_end_can_be_an_expression_of_an_existing_habit_in_action:
  fixes aimedAt :: "'e \<Rightarrow> bool"
    and existsAt :: "'e \<Rightarrow> nat"
    and habit expression :: "'e"
  assumes "existsAt habit < existsAt expression"
    "aimedAt expression"
  shows "aimedAt expression \<and> habit \<noteq> expression"
  using assms by auto

lemma the_two_augustinian_objections_characterize_finality_without_excluding_an_order_of_nearer_ends:
  fixes proximate ultimate :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and expression beatitude :: "'e"
  assumes "proximate act expression"
    "ultimate act beatitude"
  shows "\<not> (\<forall> a e. ultimate a e \<longrightarrow> \<not> (\<exists> p. proximate a p))"
  using assms by blast

lemma a_habit_can_ground_pleasure_under_the_objections_definition_only_if_its_operation_is_unimpeded:
  fixes naturalToHabit unimpeded pleasurable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "naturalToHabit act"
    "unimpeded act"
    "\<forall> a. naturalToHabit a \<longrightarrow> unimpeded a \<longrightarrow> pleasurable a"
  shows "pleasurable act"
  using assms by blast

lemma ambroses_reading_of_the_fruit_of_the_spirit_locates_the_pleasure_in_the_mind:
  fixes actOfVirtue fruit refreshesMind :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "actOfVirtue act"
    "\<forall> a. actOfVirtue a \<longrightarrow> fruit a"
    "\<forall> a. fruit a \<longrightarrow> refreshesMind a"
  shows "refreshesMind act"
  using assms by blast

lemma a_stronger_preference_for_virtue_removes_physical_pain_only_if_preference_determines_sensation:
  fixes prefersVirtue physicallyPained :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prefersVirtue act"
    "\<forall> a. prefersVirtue a \<longrightarrow> \<not> physicallyPained a"
  shows "\<not> physicallyPained act"
  using assms by blast

lemma aristotles_observation_about_delight_is_consistent_with_eleazars_choice_of_a_good_under_bodily_pain:
  fixes feelsBodilyPain choosesReasonedGood :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "feelsBodilyPain endurance"
    "choosesReasonedGood endurance"
  shows "\<not> (\<forall> a. feelsBodilyPain a \<longrightarrow> \<not> choosesReasonedGood a)"
  by (rule bodily_pain_can_coexist_with_adherence_to_a_virtuous_good[where endurance=endurance]) (use assms in auto)+

lemma the_attention_absorbed_by_pain_can_prevent_the_felt_delight_otherwise_proper_to_an_operation:
  fixes absorbedByPain attendsToAct feelsDelight :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "absorbedByPain person"
    "\<forall> p. absorbedByPain p \<longrightarrow> \<not> attendsToAct p"
    "\<forall> p. feelsDelight p \<longrightarrow> attendsToAct p"
  shows "\<not> feelsDelight person"
  by (rule pain_can_prevent_learning_through_attention[where absorbed=absorbedByPain and attendsToLesson=attendsToAct]) (use assms in auto)+

lemma what_gives_sorrow_in_the_material_act_can_be_distinct_from_what_is_loved_in_its_end:
  fixes pleasingInEnd grievousInMatter :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "pleasingInEnd endurance"
    "grievousInMatter endurance"
  shows "\<not> (\<forall> a. pleasingInEnd a \<longrightarrow> \<not> grievousInMatter a)"
  using assms by blast

lemma virtue_can_prefer_its_end_even_when_bodily_pain_prevents_the_pleasure_from_being_felt:
  fixes prefersVirtue intensePain presentlyFeelsJoy :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prefersVirtue act"
    "intensePain act"
    "\<forall> a. intensePain a \<longrightarrow> \<not> presentlyFeelsJoy a"
  shows "prefersVirtue act \<and> \<not> presentlyFeelsJoy act"
  using assms by blast

lemma the_objection_from_considered_action_requires_every_consideration_to_be_specific_prior_notice:
  fixes specificallyForeseen sudden considered :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "sudden act"
    "\<forall> a. sudden a \<longrightarrow> \<not> specificallyForeseen a"
    "\<forall> a. considered a \<longrightarrow> specificallyForeseen a"
  shows "\<not> considered act"
  using assms by blast

lemma a_general_obligation_to_consider_possible_future_trials_differs_from_foreseeing_every_particular_occurrence:
  fixes foreseen fromFortitude :: "'a \<Rightarrow> bool"
    and sudden :: "'a"
  assumes "\<not> foreseen sudden"
    "\<forall> a. fromFortitude a \<longrightarrow> foreseen a"
  shows "\<not> fromFortitude sudden"
  using assms by blast

lemma hope_looks_to_a_future_good_without_entailing_prediction_of_each_circumstance_in_which_it_may_be_sought:
  fixes hopedFor anticipated :: "'e \<Rightarrow> bool"
    and event :: "'e"
  assumes "\<not> anticipated event"
    "\<forall> e. hopedFor e \<longrightarrow> anticipated e"
  shows "\<not> hopedFor event"
  using assms by blast

lemma the_contrast_between_preparation_and_a_sudden_occasion_concerns_the_evidence_of_stable_character:
  fixes prepared behavesFirmly stableCourage :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prepared person"
    "\<forall> p. prepared p \<longrightarrow> behavesFirmly p"
    "\<not> stableCourage person"
  shows "\<not> (\<forall> p. behavesFirmly p \<longrightarrow> stableCourage p)"
  by (rule prior_preparation_can_produce_firm_behavior_without_an_established_habit[where prepared=prepared and person=person]) (use assms in auto)+

end
