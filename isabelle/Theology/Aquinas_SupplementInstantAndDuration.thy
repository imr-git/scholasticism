theory Aquinas_SupplementInstantAndDuration
  imports Aquinas_SupplementTimeAndIgnorance
begin

lemma abolition_of_successive_nights_after_the_end_excludes_a_later_night_without_excluding_a_boundary_configuration:
  fixes endTime :: "nat"
    and night :: "nat \<Rightarrow> bool"
  assumes "(\<forall> t. endTime < t \<longrightarrow> \<not> night t)"
  shows "\<not> ((\<exists> t. endTime < t \<and> night t))"
  using assms by blast

lemma a_maximal_degree_of_illumination_is_relevant_to_the_final_state_only_if_that_state_requires_solar_illumination:
  fixes noon finalState :: "nat"
    and sunlight :: "nat \<Rightarrow> nat"
  assumes "sunlight finalState < sunlight noon"
  shows "sunlight noon \<noteq> sunlight finalState"
  using assms by arith

lemma full_manifestation_of_hidden_deeds_implies_daylight_only_with_an_additional_rule_about_the_correspondence_of_event_and_time:
  fixes finalEvent :: "'e"
    and reveals daylit :: "'e \<Rightarrow> bool"
  assumes "reveals finalEvent"
      "(\<forall> x. reveals x \<longrightarrow> daylit x)"
  shows "daylit finalEvent"
  using assms by blast

lemma the_night_assigned_to_christs_rising_would_determine_the_common_hour_only_if_exemplarity_preserved_that_feature:
  fixes christ common :: "'e"
    and nocturnal :: "'e \<Rightarrow> bool"
    and exemplar :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "nocturnal christ"
      "exemplar christ common"
      "(\<forall> x y. exemplar x y \<longrightarrow> nocturnal x \<longrightarrow> nocturnal y)"
  shows "nocturnal common"
  using assms by blast

lemma the_thief_image_determines_night_only_under_a_literal_transfer_of_the_time_of_the_comparison:
  fixes thief advent :: "'e"
    and isNight :: "'e \<Rightarrow> bool"
    and compared :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "compared advent thief"
      "isNight thief"
      "(\<forall> x y. compared x y \<longrightarrow> isNight y \<longrightarrow> isNight x)"
  shows "isNight advent"
  using assms by blast

lemma a_conjecture_favouring_twilight_is_compatible_with_failure_to_know_a_unique_hour_when_more_than_one_hour_remains_open:
  fixes twilight other :: "'e"
    and possible favoured :: "'e \<Rightarrow> bool"
  assumes "favoured twilight \<and> possible twilight"
      "possible other"
      "twilight \<noteq> other"
  shows "favoured twilight \<and> \<not> ((\<forall> x y. possible x \<longrightarrow> possible y \<longrightarrow> x = y))"
  using assms by blast

lemma matching_the_last_configuration_to_an_earlier_hour_needs_no_later_interval_of_celestial_motion:
  fixes boundary earlierHour :: "'e"
    and configuration :: "'e \<Rightarrow> nat"
    and followedByMotion :: "'e \<Rightarrow> bool"
  assumes "configuration boundary = configuration earlierHour"
      "\<not> followedByMotion boundary"
  shows "((\<exists> x. configuration x = configuration boundary)) \<and> \<not> followedByMotion boundary"
  using assms by blast

lemma the_city_can_be_illuminated_in_the_absence_of_solar_light_on_the_revelatory_premise_of_divine_illumination:
  fixes city :: "'e"
    and divineLight sunlight illuminated :: "'e \<Rightarrow> bool"
  assumes "divineLight city \<and> \<not> sunlight city"
      "(\<forall> x. divineLight x \<longrightarrow> illuminated x)"
  shows "illuminated city \<and> \<not> sunlight city"
  using assms by blast

lemma two_different_fittingness_arguments_can_support_day_and_night_if_one_regards_revelation_of_deeds_and_the_other_an_unknown_date:
  fixes day night :: "'e"
    and fitsManifest fitsHidden :: "'e \<Rightarrow> bool"
  assumes "fitsManifest day"
      "fitsHidden night"
  shows "((\<exists> x. fitsManifest x)) \<and> ((\<exists> x. fitsHidden x))"
  using assms by blast

lemma a_narrated_order_of_bones_flesh_and_spirit_entails_temporal_succession_only_if_the_order_of_exposition_tracks_elapsed_time:
  fixes bones flesh spirit :: "nat"
    and narrative realTime :: "nat \<Rightarrow> nat"
  assumes "narrative bones < narrative flesh \<and> narrative flesh < narrative spirit"
      "(\<forall> x y. narrative x < narrative y \<longrightarrow> realTime x < realTime y)"
  shows "realTime bones < realTime spirit"
  proof -
    have x: "realTime bones < realTime flesh" using assms(1) assms(2)[rule_format, of bones flesh] by blast
    have y: "realTime flesh < realTime spirit" using assms(1) assms(2)[rule_format, of flesh spirit] by blast
    from x y show ?thesis by arith
  qed

lemma three_operations_with_strictly_ordered_dates_occupy_more_than_one_instant:
  fixes gather formation reunion :: "nat"
  assumes "gather < formation \<and> formation < reunion"
  shows "gather \<noteq> reunion"
  using assms by arith

lemma a_signal_with_positive_duration_can_have_an_effect_at_its_end_even_if_the_effect_has_no_positive_duration:
  fixes start stop effectTime :: "nat"
  assumes "start < stop"
      "effectTime = stop"
  shows "start < effectTime \<and> effectTime = stop"
  using assms by arith

lemma positive_time_for_a_required_local_movement_rules_out_identifying_the_whole_preparation_with_a_single_instant:
  fixes start finish :: "nat"
  assumes "start < finish"
  shows "start \<noteq> finish"
  using assms by arith

lemma the_pauline_image_of_an_eyeblink_is_compatible_with_an_interval_below_a_perceptual_threshold:
  fixes elapsed threshold :: "nat"
  assumes "elapsed < threshold"
  shows "\<not> threshold \<le> elapsed"
  using assms by arith

lemma instantaneous_operation_applies_to_the_action_attributed_immediately_to_infinite_power:
  fixes reunion :: "'e"
    and immediateInfinite instantaneous :: "'e \<Rightarrow> bool"
  assumes "immediateInfinite reunion"
      "(\<forall> x. immediateInfinite x \<longrightarrow> instantaneous x)"
  shows "instantaneous reunion"
  using assms by blast

lemma a_positive_but_imperceptible_preparation_can_end_at_the_same_instant_as_an_immediate_reunion:
  fixes beginning duration threshold preparationEnd reunion :: "nat"
  assumes "0 < duration \<and> duration < threshold"
      "preparationEnd = beginning + duration"
      "reunion = preparationEnd"
  shows "beginning < reunion \<and> reunion < beginning + threshold \<and> reunion = preparationEnd"
  using assms by arith

lemma pedagogically_separate_descriptions_can_be_ordered_even_for_operations_assigned_the_same_time:
  fixes first second :: "'e"
    and sequence timeOf :: "'e \<Rightarrow> nat"
  assumes "sequence first < sequence second"
      "timeOf first = timeOf second"
  shows "\<not> ((\<forall> x y. sequence x < sequence y \<longrightarrow> timeOf x < timeOf y))"
  proof
    assume h: "\<forall>x y. sequence x < sequence y \<longrightarrow> timeOf x < timeOf y"
    have "timeOf first < timeOf second" using h assms(1) by blast
    with assms(2) show False by simp
  qed

lemma one_operation_can_end_at_the_instant_of_another_without_either_being_strictly_earlier_at_that_boundary:
  fixes finish beginsNext :: "nat"
  assumes "finish = beginsNext"
  shows "\<not> finish < beginsNext \<and> \<not> beginsNext < finish"
  using assms by simp

lemma an_instrumental_sound_can_terminate_where_its_effect_occurs_without_the_effect_extending_to_the_sounds_start:
  fixes soundStart soundEnd effectTime :: "nat"
  assumes "soundStart < soundEnd"
      "effectTime = soundEnd"
  shows "effectTime \<noteq> soundStart \<and> effectTime = soundEnd"
  using assms by arith

end
