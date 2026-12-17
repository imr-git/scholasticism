theory Gravity_Stability_And_Apparent_Offense_Disputed
  imports Occasion_Consent_And_The_Object_Of_Scandal_Disputed
begin

lemma the_objection_from_opposition_to_charity_treats_the_complete_opposition_as_present_in_every_scandal:
  fixes calledScandal contraryToCharity mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. calledScandal a \<longrightarrow> contraryToCharity a"
    "\<forall> a. contraryToCharity a \<longrightarrow> mortal a"
  shows "\<forall> a. calledScandal a \<longrightarrow> mortal a"
  using assms by blast

lemma jeromes_interpretation_of_the_warning_in_matthew_supports_a_gravity_judgment_for_the_case_envisaged:
  fixes inText liableToEternalLoss mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. inText a \<longrightarrow> liableToEternalLoss a"
    "\<forall> a. liableToEternalLoss a \<longrightarrow> mortal a"
  shows "\<forall> a. inText a \<longrightarrow> mortal a"
  using assms by blast

lemma the_argument_from_first_corinthians_reads_an_offense_against_christ_as_an_unqualified_aversion_from_god:
  fixes woundsConscience offendsChrist turnsFromGod mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. woundsConscience a \<longrightarrow> offendsChrist a"
    "\<forall> a. offendsChrist a \<longrightarrow> turnsFromGod a"
    "\<forall> a. turnsFromGod a \<longrightarrow> mortal a"
  shows "\<forall> a. woundsConscience a \<longrightarrow> mortal a"
  using assms by blast

lemma a_venial_inducement_to_a_venial_fault_can_supply_the_contrary_argument_with_a_nonmortal_case:
  fixes scandal venial mortal :: "'a \<Rightarrow> bool"
    and inducement :: "'a"
  assumes "scandal inducement"
    "venial inducement"
    "\<forall> a. venial a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. scandal a \<longrightarrow> mortal a)"
  using assms by blast

datatype scandal_grade = VenialGrade | MortalGrade

fun direct_scandal_grade :: "scandal_grade \<Rightarrow> scandal_grade \<Rightarrow> scandal_grade" where
  "direct_scandal_grade MortalGrade means = MortalGrade" |
  "direct_scandal_grade VenialGrade means = means"

lemma the_reply_classifies_direct_active_scandal_by_both_the_intended_fault_and_the_act_chosen:
  "(direct_scandal_grade intended means = MortalGrade \<longleftrightarrow> intended = MortalGrade \<or> means = MortalGrade) \<and>
   (direct_scandal_grade intended means = VenialGrade \<longleftrightarrow> intended = VenialGrade \<and> means = VenialGrade)"
  by (cases intended; cases means) simp_all

lemma the_objection_from_christs_words_to_peter_depends_on_reading_an_obstacle_as_actual_spiritual_defection:
  fixes perfect namesObstacle passivelyScandalized :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "perfect christ"
    "namesObstacle christ"
    "\<forall> p. namesObstacle p \<longrightarrow> passivelyScandalized p"
  shows "\<exists> p. perfect p \<and> passivelyScandalized p"
  using assms by blast

lemma the_objection_from_pauls_delayed_visit_assimilates_an_outward_hindrance_to_movement_of_the_will:
  fixes perfect obstructedInTravel movedFromGood :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "perfect paul"
    "obstructedInTravel paul"
    "\<forall> p. obstructedInTravel p \<longrightarrow> movedFromGood p"
  shows "\<exists> p. perfect p \<and> movedFromGood p"
  using assms by blast

lemma the_argument_from_venial_fault_requires_the_possibility_of_a_specifically_scandalous_venial_fault:
  fixes venial inPerfectPerson passiveScandal :: "'a \<Rightarrow> bool"
    and motion :: "'a"
  assumes "venial motion \<and> inPerfectPerson motion"
    "\<forall> a. venial a \<longrightarrow> passiveScandal a"
  shows "\<exists> a. inPerfectPerson a \<and> passiveScandal a"
  using assms by blast

lemma jeromes_gloss_distinguishes_spiritual_littleness_in_the_recipient_from_perfect_adherence:
  fixes scandalized littleInThisRespect mature :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. scandalized p \<longrightarrow> littleInThisRespect p"
    "\<forall> p. mature p \<longrightarrow> \<not> littleInThisRespect p"
  shows "\<forall> p. mature p \<longrightarrow> \<not> scandalized p"
  using assms by blast

lemma peters_words_can_be_called_an_impediment_on_account_of_the_aim_of_his_affectionate_protest:
  fixes motivatedByCare impedes calledScandalBroadly :: "'a \<Rightarrow> bool"
    and protest :: "'a"
  assumes "motivatedByCare protest"
    "impedes protest"
    "\<forall> a. impedes a \<longrightarrow> calledScandalBroadly a"
  shows "motivatedByCare protest \<and> calledScandalBroadly protest"
  using assms by (rule peters_affectionate_objection_can_be_an_impediment_under_the_broader_use_of_scandal)

lemma an_external_obstacle_to_pauls_travel_can_coexist_with_the_continuing_inward_direction_of_his_will:
  fixes outwardlyHindered adheresToGod turnsFromGod :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "outwardlyHindered paul"
    "adheresToGod paul"
    "\<forall> p. adheresToGod p \<longrightarrow> \<not> turnsFromGod p"
  shows "outwardlyHindered paul \<and> \<not> turnsFromGod paul"
  using assms by blast

lemma the_psalmists_nearly_moved_feet_allow_an_approach_to_a_fall_short_of_falling:
  fixes nearFall actualFall :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "nearFall episode"
    "\<not> actualFall episode"
  shows "\<not> (\<forall> a. nearFall a \<longrightarrow> actualFall a)"
  using assms by blast

lemma the_objection_from_the_pharisees_infers_fault_in_the_speaker_from_the_hearers_response:
  fixes causesReaction culpablyGivesOccasion perfect :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "causesReaction speaker"
    "perfect speaker"
    "\<forall> p. causesReaction p \<longrightarrow> culpablyGivesOccasion p"
  shows "\<exists> p. perfect p \<and> culpablyGivesOccasion p"
  using assms by blast

lemma the_objection_from_pauls_rebuke_in_galatians_takes_a_censurable_action_as_sufficient_for_active_scandal:
  fixes receivedSpirit censurable culpablyScandalizes :: "'p \<Rightarrow> bool"
    and peter :: "'p"
  assumes "receivedSpirit peter"
    "censurable peter"
    "\<forall> p. censurable p \<longrightarrow> culpablyScandalizes p"
  shows "\<exists> p. receivedSpirit p \<and> culpablyScandalizes p"
  using assms by blast

lemma shared_venial_gravity_does_not_yield_a_common_instance_without_an_additional_distribution_premise:
  fixes venial foundAmongPerfect activeScandal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "venial act \<and> activeScandal act"
    "\<forall> a. venial a \<longrightarrow> foundAmongPerfect a"
  shows "\<exists> a. foundAmongPerfect a \<and> activeScandal a"
  using assms by blast

lemma the_opposing_argument_transfers_an_exclusion_from_the_passive_to_the_more_incompatible_active_case:
  fixes perfect admitsPassive admitsActive :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. perfect p \<longrightarrow> \<not> admitsPassive p"
    "\<forall> p. admitsActive p \<longrightarrow> admitsPassive p"
  shows "\<forall> p. perfect p \<longrightarrow> \<not> admitsActive p"
  using assms by blast

lemma a_hearers_response_to_an_upright_deed_can_have_its_source_in_the_hearer:
  fixes upright occasionTaken culpableOccasion :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "upright deed"
    "occasionTaken deed"
    "\<forall> a. upright a \<longrightarrow> \<not> culpableOccasion a"
  shows "occasionTaken deed \<and> \<not> culpableOccasion deed"
  using assms by (rule a_person_can_take_offense_at_anothers_good_act)

lemma aquinas_can_grant_the_rebuke_of_peter_without_ascribing_the_full_gravity_supposed_by_the_objection:
  fixes censurable adequateOccasion takenAsOccasion :: "'a \<Rightarrow> bool"
    and petersConduct :: "'a"
  assumes "censurable petersConduct"
    "takenAsOccasion petersConduct"
    "\<not> adequateOccasion petersConduct"
  shows "censurable petersConduct \<and> \<not> (\<forall> a. takenAsOccasion a \<longrightarrow> adequateOccasion a)"
  using assms by blast

lemma the_unexpressed_first_movement_cannot_supply_the_public_example_required_for_active_scandal:
  fixes unexpressed perceptibleToOther givesExample :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "unexpressed movement"
    "\<forall> a. unexpressed a \<longrightarrow> \<not> perceptibleToOther a"
    "\<forall> a. givesExample a \<longrightarrow> perceptibleToOther a"
  shows "\<not> givesExample movement"
  using assms by (rule an_unexpressed_thought_cannot_function_as_an_outward_example_to_another)

end
