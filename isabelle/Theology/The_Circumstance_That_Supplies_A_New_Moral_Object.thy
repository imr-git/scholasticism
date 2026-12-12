theory The_Circumstance_That_Supplies_A_New_Moral_Object
  imports Lombard_Consent_And_Free_Judgment_Arguments Moral_Identity_And_The_Accumulation_Of_Lesser_Faults
begin

lemma the_qualifications_for_anger_and_drunkenness_in_the_sermon_give_two_sufficient_cases_without_making_frequency_the_only_cause:
  fixes resentment drink :: "'a"
    and longAnger frequentDrink capital :: "'a \<Rightarrow> bool"
  assumes "longAnger resentment"
    "frequentDrink drink"
    "\<forall> a. longAnger a \<longrightarrow> capital a"
    "\<forall> a. frequentDrink a \<longrightarrow> capital a"
  shows "(capital resentment \<and> capital drink) \<and> (\<exists> a. frequentDrink a \<and> capital a)"
  using assms by blast

lemma the_passage_of_time_alone_does_not_equalize_an_anger_consented_to_for_a_grave_wrong_and_an_anger_whose_object_remains_light:
  fixes first second :: "'a"
    and duration :: "'a \<Rightarrow> nat"
    and graveObject consent grave slightObject added :: "'a \<Rightarrow> bool"
  assumes "duration first = duration second"
    "graveObject first \<and> consent first"
    "\<forall> a. graveObject a \<longrightarrow> consent a \<longrightarrow> grave a"
    "slightObject second \<and> \<not> added second"
    "\<forall> a. slightObject a \<longrightarrow> grave a \<longrightarrow> added a"
  shows "(grave first \<and> \<not> grave second) \<and> \<not> (\<forall> a b. duration a = duration b \<longrightarrow> (grave a \<longleftrightarrow> grave b))"
  using assms by metis

lemma the_masters_distinction_between_retained_delight_and_a_sudden_movement_gives_different_verdicts_before_any_external_deed:
  fixes indulged sudden :: "'a"
    and dwells firstMovement plans grave :: "'a \<Rightarrow> bool"
  assumes "dwells indulged"
    "firstMovement sudden"
    "\<forall> a. dwells a \<longrightarrow> grave a"
    "\<forall> a. firstMovement a \<longrightarrow> \<not> grave a"
    "\<not> plans indulged \<and> \<not> plans sudden"
  shows "(grave indulged \<and> \<not> grave sudden) \<and> (\<not> plans indulged \<and> \<not> plans sudden)"
  using assms by blast

lemma for_a_grave_object_equal_elapsed_time_can_accompany_different_judgments_depending_on_rational_approval:
  fixes retained resisted :: "'a"
    and duration :: "'a \<Rightarrow> nat"
    and dwells plans grave approves graveObject :: "'a \<Rightarrow> bool"
  assumes "dwells retained"
    "\<not> plans retained"
    "\<forall> a. dwells a \<longrightarrow> grave a"
    "\<not> approves resisted"
    "\<forall> a. grave a \<longrightarrow> approves a"
    "duration retained = duration resisted"
    "\<not> plans resisted"
    "graveObject retained \<and> graveObject resisted"
  shows "(graveObject retained \<and> graveObject resisted) \<and> (grave retained \<and> \<not> grave resisted) \<and> \<not> (\<forall> a b. duration a = duration b \<longrightarrow> (grave a \<longleftrightarrow> grave b))"
proof -
 note h = the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent[where retained=retained and resisted=resisted and duration=duration and lingers=dwells and plan=plans and grave=grave and deliberatelyEntertains=approves, OF assms(1-7)]
 from h assms(8) show ?thesis by blast
qed

lemma a_generous_material_deed_can_be_vitiated_by_a_further_end_chosen_for_the_sake_of_vainglory:
  fixes gift :: "'a"
    and alms seeksDisplay completeGood :: "'a \<Rightarrow> bool"
  assumes "alms gift"
    "seeksDisplay gift"
    "\<forall> a. seeksDisplay a \<longrightarrow> \<not> completeGood a"
  shows "(alms gift \<and> \<not> completeGood gift) \<and> \<not> (\<forall> a. alms a \<longrightarrow> completeGood a)"
  using assms by blast

lemma a_purpose_can_vitiate_a_materially_good_deed_by_supplying_a_specific_disorder_of_its_own:
  fixes gift :: "'a"
    and alms display specificDisorder merelyAccessory :: "'a \<Rightarrow> bool"
  assumes "alms gift"
    "display gift"
    "\<forall> a. display a \<longrightarrow> specificDisorder a"
    "\<forall> a. merelyAccessory a \<longrightarrow> \<not> specificDisorder a"
  shows "(alms gift \<and> specificDisorder gift) \<and> \<not> merelyAccessory gift"
  using assms by blast

lemma an_accidental_feature_restricted_to_the_grade_of_its_subject_cannot_on_its_own_exceed_that_grade:
  fixes feature :: "'c"
    and remainsWithin exceeds mere :: "'c \<Rightarrow> bool"
  assumes "mere feature"
    "\<forall> c. mere c \<longrightarrow> remainsWithin c"
    "\<forall> c. remainsWithin c \<longrightarrow> \<not> exceeds c"
  shows "remainsWithin feature \<and> \<not> exceeds feature"
  using assms by blast

lemma a_feature_that_adds_a_distinct_wrong_against_justice_changes_the_moral_species_when_it_supplies_aversion:
  fixes feature :: "'c"
    and mere specific aversion violatesMaritalJustice :: "'c \<Rightarrow> bool"
  assumes "violatesMaritalJustice feature"
    "\<forall> c. violatesMaritalJustice c \<longrightarrow> aversion c"
    "\<forall> c. aversion c \<longrightarrow> specific c"
    "\<forall> c. mere c \<longrightarrow> \<not> specific c"
  shows "(violatesMaritalJustice feature \<and> specific feature \<and> \<not> mere feature) \<and> \<not> (\<forall> c. violatesMaritalJustice c \<longrightarrow> mere c)"
proof -
 have a: "aversion feature" using assms(1,2) by blast
 note n = a_species_changing_condition_exceeds_a_mere_circumstance[where merelyCircumstantial=mere and newSpecificDifference=specific and introducesAversion=aversion and c=feature, OF a assms(3,4)]
 from n a assms(1,3) show ?thesis by blast
qed

end
