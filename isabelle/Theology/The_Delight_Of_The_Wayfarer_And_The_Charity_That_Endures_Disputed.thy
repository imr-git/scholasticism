theory The_Delight_Of_The_Wayfarer_And_The_Charity_That_Endures_Disputed
  imports Lombard_Perseverance_And_Divine_Love_Arguments The_Effects_The_Mirror_And_The_Movements_Of_Contemplation_Disputed
begin

lemma the_intellectual_character_of_vision_does_not_exclude_delight_in_the_beloved_which_it_reaches:
  fixes loves studies enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "loves person truth"
    "\<forall> p t. loves p t \<longrightarrow> studies p t"
    "\<forall> p t. loves p t \<longrightarrow> studies p t \<longrightarrow> enjoys p t"
  shows "studies person truth \<and> enjoys person truth"
  by (rule gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love[where loves=loves and studies=studies and enjoys=enjoys and contemplative=person and principle=truth, OF assms])

lemma gregorys_order_from_love_to_vision_and_delight_passes_between_distinct_powers:
  fixes loves studies enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "loves person truth"
    "\<forall> p t. loves p t \<longrightarrow> studies p t"
    "\<forall> p t. loves p t \<longrightarrow> studies p t \<longrightarrow> enjoys p t"
  shows "studies person truth \<and> enjoys person truth"
  by (rule the_intellectual_character_of_vision_does_not_exclude_delight_in_the_beloved_which_it_reaches[where loves=loves and studies=studies and enjoys=enjoys and person=person and truth=truth, OF assms])

lemma the_obstacle_against_which_a_person_struggles_can_differ_from_the_object_for_which_the_person_struggles:
  fixes resists loves enjoys :: "'o \<Rightarrow> bool"
    and burden truth :: "'o"
  assumes "resists burden \<and> \<not> loves burden"
    "loves truth"
    "\<forall> item. loves item \<longrightarrow> enjoys item"
  shows "burden \<noteq> truth \<and> enjoys truth"
  using assms by metis

lemma opposition_to_a_difficulty_does_not_entail_opposition_to_the_truth_attained_through_it:
  fixes resists loves enjoys :: "'o \<Rightarrow> bool"
    and burden truth :: "'o"
  assumes "resists burden \<and> \<not> loves burden"
    "loves truth"
    "\<forall> item. loves item \<longrightarrow> enjoys item"
  shows "burden \<noteq> truth \<and> enjoys truth"
  by (rule the_obstacle_against_which_a_person_struggles_can_differ_from_the_object_for_which_the_person_struggles[where resists=resists and loves=loves and enjoys=enjoys and burden=burden and truth=truth, OF assms])

lemma an_imperfect_present_knowledge_can_still_be_pleasant_in_the_measure_of_what_is_attained:
  fixes partialAttainment delightful complete :: "'e \<Rightarrow> bool"
    and glimpse :: "'e"
  assumes "partialAttainment glimpse \<and> \<not> complete glimpse"
    "\<forall> e. partialAttainment e \<longrightarrow> delightful e"
  shows "delightful glimpse \<and> \<not> (\<forall> e. delightful e \<longrightarrow> complete e)"
  using assms by blast

lemma a_limited_grasp_of_a_loved_truth_can_give_pleasure_before_the_fullness_of_vision:
  fixes partialAttainment delightful complete :: "'e \<Rightarrow> bool"
    and glimpse :: "'e"
  assumes "partialAttainment glimpse \<and> \<not> complete glimpse"
    "\<forall> e. partialAttainment e \<longrightarrow> delightful e"
  shows "delightful glimpse \<and> \<not> (\<forall> e. delightful e \<longrightarrow> complete e)"
  by (rule an_imperfect_present_knowledge_can_still_be_pleasant_in_the_measure_of_what_is_attained[where partialAttainment=partialAttainment and delightful=delightful and complete=complete and glimpse=glimpse, OF assms])

lemma gregorys_reading_of_jacobs_limp_allows_worldly_attachment_to_weaken_as_the_love_of_god_strengthens:
  fixes weakened reliedOn :: "'a \<Rightarrow> bool"
    and attachment divineLove :: "'a"
  assumes "weakened attachment \<and> \<not> reliedOn attachment"
    "reliedOn divineLove"
  shows "attachment \<noteq> divineLove \<and> \<not> (\<forall> a. reliedOn a \<longrightarrow> a = attachment)"
  using assms by metis

lemma the_limp_and_the_sound_leg_identify_different_supports_under_gregorys_allegory:
  fixes weakened reliedOn :: "'a \<Rightarrow> bool"
    and attachment divineLove :: "'a"
  assumes "weakened attachment \<and> \<not> reliedOn attachment"
    "reliedOn divineLove"
  shows "attachment \<noteq> divineLove \<and> \<not> (\<forall> a. reliedOn a \<longrightarrow> a = attachment)"
  by (rule gregorys_reading_of_jacobs_limp_allows_worldly_attachment_to_weaken_as_the_love_of_god_strengthens[where weakened=weakened and reliedOn=reliedOn and attachment=attachment and divineLove=divineLove, OF assms])

lemma wisdoms_fellowship_can_be_pleasant_in_both_the_operation_and_the_object_attained:
  fixes fitting beloved pleasantAct pleasantObject :: "'e \<Rightarrow> bool"
    and contemplation :: "'e"
  assumes "fitting contemplation"
    "beloved contemplation"
    "\<forall> e. fitting e \<longrightarrow> pleasantAct e"
    "\<forall> e. beloved e \<longrightarrow> pleasantObject e"
  shows "pleasantAct contemplation \<and> pleasantObject contemplation"
  by (rule delight_in_the_object_and_delight_in_the_operation_have_distinct_grounds[where fittingActivity=fitting and reachesBeloved=beloved and pleasantInExercise=pleasantAct and pleasantInObject=pleasantObject and contemplation=contemplation, OF assms])

lemma pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends:
  fixes way glory :: "'t"
    and love imperfect :: "'t \<Rightarrow> bool"
  assumes "love way \<and> imperfect way"
    "love glory \<and> \<not> imperfect glory"
  shows "(love way \<and> love glory) \<and> \<not> (\<forall> t. love t \<longrightarrow> imperfect t)"
  by (rule abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing[where way=way and glory=glory and love=love and imperfect=imperfect, OF assms])

lemma the_enduring_charity_of_contemplation_does_not_require_the_wayfarers_present_mode_to_persist:
  fixes way glory :: "'t"
    and love imperfect :: "'t \<Rightarrow> bool"
  assumes "love way \<and> imperfect way"
    "love glory \<and> \<not> imperfect glory"
  shows "(love way \<and> love glory) \<and> \<not> (\<forall> t. love t \<longrightarrow> imperfect t)"
  by (rule pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends[where way=way and glory=glory and love=love and imperfect=imperfect, OF assms])

lemma augustines_return_from_a_brief_taste_is_compatible_with_the_endurance_of_the_truth_tasted:
  fixes remains attending :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "remains first"
    "remains later"
    "attending first"
    "\<not> attending later"
  shows "(remains first \<and> attending first) \<and> (remains later \<and> \<not> attending later)"
  by (rule the_endurance_of_a_contemplated_object_differs_from_continuity_of_attention[where truthRemains=remains and attending=attending and first=first and later=later, OF assms])

lemma the_endurance_of_other_contemplative_acts_is_compatible_with_an_interruption_at_the_summit:
  fixes remains attending :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "remains first"
    "remains later"
    "attending first"
    "\<not> attending later"
  shows "(remains first \<and> attending first) \<and> (remains later \<and> \<not> attending later)"
  by (rule augustines_return_from_a_brief_taste_is_compatible_with_the_endurance_of_the_truth_tasted[where remains=remains and attending=attending and first=first and later=later, OF assms])

lemma describing_intellective_life_as_above_the_ordinary_human_measure_does_not_show_it_is_short_lived:
  fixes elevated incorruptible canEndure :: "'m \<Rightarrow> bool"
    and intellectual :: "'m"
  assumes "elevated intellectual"
    "incorruptible intellectual"
    "\<forall> m. incorruptible m \<longrightarrow> canEndure m"
  shows "elevated intellectual \<and> \<not> (\<forall> m. elevated m \<longrightarrow> \<not> canEndure m)"
  using assms by blast

lemma the_intellects_elevated_operation_can_be_called_enduring_under_the_premise_of_its_incorruptibility:
  fixes elevated incorruptible canEndure :: "'m \<Rightarrow> bool"
    and intellectual :: "'m"
  assumes "elevated intellectual"
    "incorruptible intellectual"
    "\<forall> m. incorruptible m \<longrightarrow> canEndure m"
  shows "elevated intellectual \<and> \<not> (\<forall> m. elevated m \<longrightarrow> \<not> canEndure m)"
  by (rule describing_intellective_life_as_above_the_ordinary_human_measure_does_not_show_it_is_short_lived[where elevated=elevated and incorruptible=incorruptible and canEndure=canEndure and intellectual=intellectual, OF assms])

lemma marys_chosen_part_can_persist_in_charity_even_as_its_mode_of_knowledge_changes:
  fixes way glory :: "'t"
    and loves limited :: "'t \<Rightarrow> bool"
  assumes "loves way \<and> limited way"
    "loves glory \<and> \<not> limited glory"
  shows "(loves way \<and> loves glory) \<and> \<not> (\<forall> t. loves t \<longrightarrow> limited t)"
  by (rule pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends[where way=way and glory=glory and love=loves and imperfect=limited, OF assms])

end
