theory Wholehearted_Love_And_Its_Fulfillment_Disputed
  imports The_Principles_And_Consequences_Of_Charity_Disputed
begin

lemma the_objection_from_the_mode_of_virtue_treats_wholeheartedness_as_a_mode_supplied_from_outside_charity:
  fixes excludedMode underPrecept :: "'m \<Rightarrow> bool"
    and wholeheartedness :: "'m"
  assumes "excludedMode wholeheartedness"
    "\<forall> m. excludedMode m \<longrightarrow> \<not> underPrecept m"
  shows "\<not> underPrecept wholeheartedness"
  using assms by blast

lemma the_objection_from_totality_would_make_every_venial_fault_mortal_if_every_interruption_broke_the_precept_in_that_way:
  fixes venial interruptsAct mortal :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "venial lapse"
    "\<forall> a. venial a \<longrightarrow> interruptsAct a"
    "\<forall> a. interruptsAct a \<longrightarrow> mortal a"
  shows "venial lapse \<and> mortal lapse"
  using assms by blast

lemma the_objection_from_counsel_requires_every_sense_of_perfection_to_lie_outside_precept:
  fixes perfect aCounselOnly underPrecept :: "'a \<Rightarrow> bool"
    and wholeLove :: "'a"
  assumes "perfect wholeLove"
    "\<forall> a. perfect a \<longrightarrow> aCounselOnly a"
    "\<forall> a. aCounselOnly a \<longrightarrow> \<not> underPrecept a"
  shows "\<not> underPrecept wholeLove"
  using assms by blast

lemma deuteronomy_six_explicitly_qualifies_the_love_command_with_the_whole_heart:
  fixes expressedInCommand belongsToPrecept :: "'m \<Rightarrow> bool"
    and wholeheartedness :: "'m"
  assumes "expressedInCommand wholeheartedness"
    "\<forall> m. expressedInCommand m \<longrightarrow> belongsToPrecept m"
  shows "belongsToPrecept wholeheartedness"
  using assms by blast

lemma a_mode_intrinsic_to_the_act_being_commanded_can_fall_under_that_very_precept:
  fixes commandedAsVirtuous hasOwnMode rightlyOrdered :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "commandedAsVirtuous act"
    "\<forall> a. commandedAsVirtuous a \<longrightarrow> hasOwnMode a"
    "\<forall> a. hasOwnMode a \<longrightarrow> rightlyOrdered a"
  shows "rightlyOrdered act"
  using assms by (rule the_precept_of_a_virtuous_act_includes_its_constitutive_order)

lemma an_interruption_of_actual_love_on_the_way_does_not_by_itself_remove_the_habitual_direction_of_the_heart:
  fixes retainsCharity actImpeded lostHabit :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "retainsCharity pilgrim"
    "actImpeded pilgrim"
    "\<forall> p. lostHabit p \<longrightarrow> \<not> retainsCharity p"
  shows "\<not> (\<forall> p. actImpeded p \<longrightarrow> lostHabit p)"
  using assms by (rule an_obstacle_to_a_particular_act_need_not_destroy_the_habit_already_present)

lemma the_perfection_sought_in_the_counsels_can_be_intermediate_between_habitual_rectitude_and_complete_actual_attention:
  fixes furtherThan :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and habitual counseled finalState :: "'s"
  assumes "furtherThan counseled habitual"
    "furtherThan finalState counseled"
    "\<forall> x y. furtherThan x y \<longrightarrow> x \<noteq> y"
  shows "counseled \<noteq> habitual \<and> finalState \<noteq> counseled"
  using assms by blast

lemma the_objection_from_the_spiritual_sense_of_heart_requires_heart_and_soul_to_name_the_same_function:
  fixes namesFunction :: "'t \<Rightarrow> 'f"
    and partOf :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and redundantAfter :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and heart soul :: "'t"
  assumes "namesFunction heart = namesFunction soul \<or> partOf (namesFunction heart) (namesFunction soul)"
    "\<forall> x y. namesFunction x = namesFunction y \<longrightarrow> redundantAfter x y"
    "\<forall> x y. partOf (namesFunction x) (namesFunction y) \<longrightarrow> redundantAfter x y"
  shows "redundantAfter heart soul"
  using assms by blast

lemma the_objection_from_strengths_dependence_on_the_heart_requires_dependence_to_make_a_second_term_redundant:
  fixes dependsOn redundantAfter :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and strength heart :: "'f"
  assumes "dependsOn strength heart"
    "\<forall> x y. dependsOn x y \<longrightarrow> redundantAfter x y"
  shows "redundantAfter strength heart"
  using assms by blast

lemma the_objection_from_matthews_additional_term_requires_every_adequate_wording_to_share_the_same_explicit_vocabulary:
  fixes namesMind adequate :: "'t \<Rightarrow> bool"
    and deuteronomy :: "'t"
  assumes "\<not> namesMind deuteronomy"
    "\<forall> t. adequate t \<longrightarrow> namesMind t"
  shows "\<not> adequate deuteronomy"
  using assms by blast

lemma the_contrary_appeal_to_scripture_treats_the_received_wording_as_authoritative:
  fixes scriptural authoritative :: "'t \<Rightarrow> bool"
    and commandText :: "'t"
  assumes "scriptural commandText"
    "\<forall> t. scriptural t \<longrightarrow> authoritative t"
  shows "authoritative commandText"
  using assms by blast

datatype love_text_witness = WitnessDeuteronomy | WitnessMatthew | WitnessMark | WitnessLuke
datatype function_of_love_text = TextWill | TextLowerAppetite | TextIntellect | TextExteriorExecution

fun explicitly_names_love_function :: "love_text_witness \<Rightarrow> function_of_love_text \<Rightarrow> bool" where
  "explicitly_names_love_function WitnessDeuteronomy f = (f \<noteq> TextIntellect)" |
  "explicitly_names_love_function WitnessMatthew f = (f \<noteq> TextExteriorExecution)" |
  "explicitly_names_love_function WitnessMark f = True" |
  "explicitly_names_love_function WitnessLuke f = True"

lemma the_terms_of_deuteronomy_and_matthew_together_cover_the_four_functions_explicit_in_mark_and_luke:
  "(explicitly_names_love_function WitnessDeuteronomy f \<or> explicitly_names_love_function WitnessMatthew f) \<and>
   (explicitly_names_love_function WitnessMark f \<and> explicitly_names_love_function WitnessLuke f) \<and>
   (\<not> explicitly_names_love_function WitnessDeuteronomy TextIntellect \<and> \<not> explicitly_names_love_function WitnessMatthew TextExteriorExecution)"
  by (cases f) simp_all

lemma the_objection_from_jerome_and_deuteronomy_concludes_that_a_divine_precept_is_in_some_sense_possible:
  fixes divinelyCommanded fulfilable :: "'c \<Rightarrow> bool"
    and precept :: "'c"
  assumes "divinelyCommanded precept"
    "\<forall> c. divinelyCommanded c \<longrightarrow> fulfilable c"
  shows "fulfilable precept"
  using assms by blast

lemma pauls_language_about_blamelessness_challenges_equating_every_incomplete_observance_with_mortal_transgression:
  fixes livesHere fulfillsPerfectly mortal :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "livesHere believer \<and> \<not> mortal believer"
    "\<forall> p. livesHere p \<longrightarrow> \<not> fulfillsPerfectly p"
  shows "\<not> (\<forall> p. \<not> fulfillsPerfectly p \<longrightarrow> mortal p)"
  using assms by blast

lemma the_psalms_use_of_an_illuminating_precept_supports_a_possible_direction_of_action:
  fixes guidesToSalvation actionable :: "'c \<Rightarrow> bool"
    and precept :: "'c"
  assumes "guidesToSalvation precept"
    "\<forall> c. guidesToSalvation c \<longrightarrow> actionable c"
  shows "actionable precept"
  using assms by blast

lemma augustines_requirement_of_an_unimpeded_love_excludes_complete_actual_fulfillment_while_restraint_is_still_needed:
  fixes mustStillRestrain perfectlyFulfilled :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "mustStillRestrain pilgrim"
    "\<forall> p. perfectlyFulfilled p \<longrightarrow> \<not> mustStillRestrain p"
  shows "\<not> perfectlyFulfilled pilgrim"
  using assms by blast

lemma possible_observance_by_a_wayfarer_coexists_with_failure_to_reach_the_final_perfection_already:
  fixes fulfillsOnWay hasArrived :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "fulfillsOnWay pilgrim"
    "\<not> hasArrived pilgrim"
  shows "\<not> (\<forall> p. fulfillsOnWay p \<longrightarrow> hasArrived p)"
  using assms by (rule being_a_perfect_wayfarer_is_consistent_with_not_having_arrived_at_the_goal)

lemma remaining_in_the_order_prescribed_can_exclude_blame_even_before_the_intended_end_is_reached:
  fixes actsAgainstLove reachesFullness faultyOnThisGround :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "\<not> actsAgainstLove pilgrim"
    "\<not> reachesFullness pilgrim"
    "\<forall> p. faultyOnThisGround p \<longrightarrow> actsAgainstLove p"
  shows "\<not> reachesFullness pilgrim \<and> \<not> faultyOnThisGround pilgrim"
  using assms by blast

lemma knowing_the_destination_can_guide_present_action_before_the_destination_is_attained:
  fixes knowsEnd canDirectCourse hasArrived :: "'p \<Rightarrow> bool"
    and runner :: "'p"
  assumes "knowsEnd runner"
    "\<forall> p. knowsEnd p \<longrightarrow> canDirectCourse p"
    "\<not> hasArrived runner"
  shows "canDirectCourse runner \<and> \<not> hasArrived runner"
  using assms by blast

end
