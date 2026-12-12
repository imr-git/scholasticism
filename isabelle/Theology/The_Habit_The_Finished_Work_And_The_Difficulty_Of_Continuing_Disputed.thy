theory The_Habit_The_Finished_Work_And_The_Difficulty_Of_Continuing_Disputed
  imports The_Good_Of_Grace_The_Scope_Of_Endurance_And_Sorrow_At_Delay_Disputed
begin

lemma the_comparison_with_continence_excludes_perfect_virtue_only_under_the_same_sense_of_perseverance:
  fixes higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and perfectVirtue :: "'v \<Rightarrow> bool"
    and continence perseverance :: "'v"
  assumes "higher continence perseverance"
    "\<not> perfectVirtue continence"
    "\<forall> v w. higher v w \<longrightarrow> perfectVirtue w \<longrightarrow> perfectVirtue v"
  shows "\<not> perfectVirtue perseverance"
  using assms by blast

lemma augustines_completed_perseverance_cannot_be_concluded_from_an_ongoing_life_spent_in_good_acts:
  fixes alive completedLife continuedToDeath hasHabit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "alive person"
    "\<forall> p. alive p \<longrightarrow> \<not> completedLife p"
    "\<forall> p. continuedToDeath p \<longrightarrow> completedLife p"
    "hasHabit person"
  shows "hasHabit person \<and> \<not> continuedToDeath person"
  using assms by blast

lemma stability_as_a_condition_of_every_virtue_does_not_give_every_act_the_added_difficulty_of_long_duration:
  fixes continuesGood meetsLongDifficulty :: "'a \<Rightarrow> bool"
    and ordinary longTrial :: "'a"
  assumes "continuesGood ordinary \<and> \<not> meetsLongDifficulty ordinary"
    "continuesGood longTrial \<and> meetsLongDifficulty longTrial"
  shows "(\<exists> a. continuesGood a \<and> \<not> meetsLongDifficulty a) \<and> (\<exists> a. continuesGood a \<and> meetsLongDifficulty a)"
  by (rule perseverance_can_name_continuity_generally_and_a_response_to_protracted_difficulty[where simpleAct=ordinary and longTrial=longTrial and continuesGood=continuesGood and overcomesProtractedDifficulty=meetsLongDifficulty]) (use assms in auto)+

lemma andronicuss_directive_habit_allows_fitting_persistence_and_fitting_cessation_under_distinct_conditions:
  fixes oughtContinue oughtStop agreesWithContinuance agreesWithStopping :: "'a \<Rightarrow> bool"
    and unfinished completed :: "'a"
  assumes "oughtContinue unfinished"
    "oughtStop completed"
    "\<forall> a. oughtContinue a \<longrightarrow> agreesWithContinuance a"
    "\<forall> a. oughtStop a \<longrightarrow> agreesWithStopping a"
  shows "agreesWithContinuance unfinished \<and> agreesWithStopping completed"
  using assms by blast

lemma a_person_with_more_ordered_passions_can_persevere_in_a_better_good_with_less_subjective_difficulty: "\<exists>(better_good::nat) (lesser_good::nat) (better_struggle::nat) (lesser_struggle::nat). lesser_good < better_good \<and> better_struggle < lesser_struggle"
  by (rule exI[of _ 4], rule exI[of _ 2], rule exI[of _ 1], rule exI[of _ 3], simp)

lemma a_builders_present_habit_and_begun_work_do_not_establish_its_completion_or_continuance_to_the_end_of_life:
  fixes hasHabit begun completeWork continuedToDeath :: "'a \<Rightarrow> bool"
    and unfinished finishedEarly :: "'a"
  assumes "hasHabit unfinished \<and> begun unfinished \<and> \<not> completeWork unfinished"
    "completeWork finishedEarly \<and> \<not> continuedToDeath finishedEarly"
  shows "\<not> (\<forall> a. hasHabit a \<longrightarrow> begun a \<longrightarrow> completeWork a) \<and> \<not> (\<forall> a. completeWork a \<longrightarrow> continuedToDeath a)"
  using assms by blast

lemma stability_of_a_habit_in_its_subject_and_the_intention_to_endure_length_are_distinguishable:
  fixes comesFromStableHabit addressesLength :: "'a \<Rightarrow> bool"
    and brief :: "'a"
  assumes "comesFromStableHabit brief"
    "\<not> addressesLength brief"
  shows "\<not> (\<forall> a. comesFromStableHabit a \<longrightarrow> addressesLength a)"
  using assms by blast

lemma material_agreement_with_temperance_over_sensible_privations_cannot_by_itself_set_the_only_affiliation:
  fixes concernsTactilePrivations alliedToTemperance alliedToFortitude :: "'v \<Rightarrow> bool"
    and perseverance :: "'v"
  assumes "concernsTactilePrivations perseverance"
    "\<forall> v. concernsTactilePrivations v \<longrightarrow> alliedToTemperance v"
    "\<forall> v. alliedToTemperance v \<longrightarrow> \<not> alliedToFortitude v"
  shows "\<not> alliedToFortitude perseverance"
  using assms by blast

lemma persistence_in_the_face_of_a_strong_passion_does_not_entail_that_perseverance_as_a_habit_never_moderates_passion:
  fixes perseverance moderatesFearOfWeariness :: "'a \<Rightarrow> bool"
    and prolonged :: "'a"
  assumes "perseverance prolonged"
    "moderatesFearOfWeariness prolonged"
  shows "\<not> (\<forall> a. perseverance a \<longrightarrow> \<not> moderatesFearOfWeariness a)"
  using assms by blast

lemma augustines_claim_that_finished_perseverance_cannot_be_lost_does_not_give_every_present_habit_this_status:
  fixes hasHabit completedAct cannotLose :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasHabit person"
    "\<forall> p. hasHabit p \<longrightarrow> completedAct p"
    "\<forall> p. completedAct p \<longrightarrow> cannotLose p"
  shows "cannotLose person"
  using assms by blast

lemma ciceros_perseverance_has_a_place_in_the_proved_classification_of_the_works_of_fortitude:
  "\<exists>m s. courage_component m s = Perseverance_Through_Duration"
proof -
  from each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude
  have all_parts: "\<forall>p :: courageous_component. \<exists>m s. courage_component m s = p" by (rule conjunct1)
  from all_parts[THEN spec, of Perseverance_Through_Duration] show ?thesis .
qed

lemma steadfastness_in_the_face_of_length_supplies_a_formal_ground_for_linking_perseverance_to_fortitude:
  fixes firmInDifficulty handlesDuration secondaryToCourage :: "'v \<Rightarrow> bool"
    and perseverance :: "'v"
  assumes "firmInDifficulty perseverance"
    "handlesDuration perseverance"
    "\<forall> v. firmInDifficulty v \<longrightarrow> handlesDuration v \<longrightarrow> secondaryToCourage v"
  shows "secondaryToCourage perseverance"
  by (rule perseverance_is_allied_to_fortitude_by_steadiness_under_difficulty[where perseverance=perseverance and maintainsFirmnessInDifficulty=firmInDifficulty and handlesDuration=handlesDuration and secondaryToCourage=secondaryToCourage]) (use assms in auto)+

lemma the_fear_of_exhaustion_in_a_prolonged_work_provides_a_passion_moderated_by_the_special_virtue:
  fixes longWork fearsFatigue withinScope :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "longWork work"
    "fearsFatigue work"
    "\<forall> a. longWork a \<longrightarrow> fearsFatigue a \<longrightarrow> withinScope a"
  shows "\<exists> a. longWork a \<and> withinScope a"
  using assms by blast

lemma a_break_before_the_end_is_incompatible_with_augustines_completed_perseverance_in_the_sense_of_matthew_twenty_four:
  fixes inLife continues :: "'t \<Rightarrow> bool"
    and lapse :: "'t"
  assumes "inLife lapse"
    "\<not> continues lapse"
  shows "\<not> (\<forall> t. inLife t \<longrightarrow> continues t)"
  using assms by blast

end
