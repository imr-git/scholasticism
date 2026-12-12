theory Aquinas_FiveExternalSensesAndTheReceptionOfSensibleForm
  imports Aquinas_NutritionGrowthAndTheProductionOfAnotherLivingIndividual
begin

lemma counting_every_kind_of_accident_would_require_a_proper_sense_even_for_one_that_cannot_stimulate_a_sense_in_its_own_right:
  fixes feature :: "'kind"
    and accident stimulates :: "'kind \<Rightarrow> bool"
    and proper :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "accident feature \<and> \<not> stimulates feature"
    "\<forall> s x. proper s x \<longrightarrow> stimulates x"
  shows "(accident feature \<and> \<not> (\<exists> s. proper s feature)) \<and> \<not> (\<forall> x. accident x \<longrightarrow> (\<exists> s. proper s x))"
  using assms by blast

lemma a_common_sensible_counted_as_per_se_would_need_a_separate_sense_only_if_the_formal_object_were_always_proper_to_one_sense:
  fixes sight touch :: "'person"
    and figure :: "'kind"
    and discerns :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and common :: "'kind \<Rightarrow> bool"
  assumes "common figure \<and> discerns sight figure \<and> discerns touch figure"
    "sight \<noteq> touch"
  shows "(\<exists> x. common x \<and> discerns sight x \<and> discerns touch x) \<and> \<not> (\<forall> p q x. common x \<longrightarrow> discerns p x \<longrightarrow> discerns q x \<longrightarrow> p = q)"
  using assms by blast

lemma the_hot_and_cold_and_the_wet_and_dry_require_distinct_tactile_faculties_if_each_specific_faculty_has_one_contrariety:
  fixes thermal moisture :: "'person"
    and temperature wetness :: "'kind"
    and range :: "'person \<Rightarrow> 'kind"
  assumes "range thermal = temperature"
    "range moisture = wetness"
    "temperature \<noteq> wetness"
  shows "thermal \<noteq> moisture \<and> range thermal \<noteq> range moisture"
  using assms by metis

lemma taking_taste_as_a_species_of_touch_excludes_their_being_coordinate_only_if_coordinate_kinds_never_contain_one_another:
  fixes tongue :: "'person"
    and taste touch :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and coordinate :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts tongue taste"
    "\<forall> p. acts p taste \<longrightarrow> acts p touch"
    "\<forall> x y. coordinate x y \<longrightarrow> \<not> (\<exists> p. acts p x \<and> acts p y)"
  shows "(acts tongue taste \<and> acts tongue touch) \<and> \<not> coordinate taste touch"
  using assms by blast

lemma aristotles_no_sixth_sense_excludes_an_extra_modality_only_given_exhaustion_by_contact_and_the_distance_media:
  fixes contact distant included :: "'kind \<Rightarrow> bool"
  assumes "\<forall> s. contact s \<or> distant s"
    "\<forall> s. contact s \<longrightarrow> included s"
    "\<forall> s. distant s \<longrightarrow> included s"
  shows "(\<forall> s. included s) \<and> \<not> (\<exists> s. \<not> included s)"
  using assms by blast

lemma a_common_medium_for_sound_and_color_is_compatible_with_distinct_proper_stimuli_and_distinct_powers:
  fixes sight hearing :: "'person"
    and color sound air :: "'kind"
    and obj medium :: "'person \<Rightarrow> 'kind"
    and available :: "'kind \<Rightarrow> bool"
  assumes "obj sight = color"
    "obj hearing = sound"
    "color \<noteq> sound"
    "available color \<and> available sound"
    "medium sight = air \<and> medium hearing = air"
  shows "(sight \<noteq> hearing \<and> medium sight = medium hearing) \<and> \<not> (\<forall> x y. medium x = medium y \<longrightarrow> x = y)"
  proof -
  have d: "sight \<noteq> hearing" using the_passive_senses_of_color_and_sound_differ_by_the_proper_character_of_the_stimulus[where sight=sight and hearing=hearing and obj=obj and available=available] assms by blast
  show ?thesis using d assms by metis
qed

lemma the_unchanged_color_of_the_seeing_eye_and_the_warmed_insentient_stone_separate_two_directions_of_implication:
  fixes eye stone :: "'kind"
    and physically senses intentionally :: "'kind \<Rightarrow> bool"
  assumes "senses eye \<and> \<not> physically eye"
    "physically stone"
    "\<not> intentionally stone"
    "\<forall> x. senses x \<longrightarrow> intentionally x"
  shows "(\<not> (\<forall> x. physically x \<longrightarrow> senses x) \<and> \<not> (\<forall> x. senses x \<longrightarrow> physically x)) \<and> eye \<noteq> stone"
  proof -
  have s: "physically stone \<and> \<not> senses stone" using incidental_heating_does_not_amount_to_sensing_heat[where stone=stone and warmed=physically and receivesIntentionally=intentionally and sensesHeat=senses] assms by blast
  show ?thesis using s assms by metis
qed

lemma percussion_and_alteration_supply_different_changes_on_the_side_of_an_object_though_both_leave_the_organ_unchanged_in_the_relevant_respect:
  fixes sight sound smell :: "'kind"
    and sourceChanges organChanges localMotion :: "'kind \<Rightarrow> bool"
  assumes "\<not> sourceChanges sight \<and> \<not> organChanges sight"
    "sourceChanges sound \<and> localMotion sound \<and> \<not> organChanges sound"
    "sourceChanges smell \<and> \<not> localMotion smell \<and> \<not> organChanges smell"
  shows "(sight \<noteq> sound \<and> sight \<noteq> smell \<and> sound \<noteq> smell) \<and> \<not> (\<forall> x. sourceChanges x \<longrightarrow> organChanges x)"
  using assms by metis

lemma a_quality_capable_of_altering_an_inanimate_body_can_be_a_sensible_stimulus_without_making_every_accident_a_proper_stimulus:
  fixes heat relation :: "'kind"
    and accident alterative proper :: "'kind \<Rightarrow> bool"
  assumes "accident heat \<and> alterative heat \<and> accident relation \<and> \<not> alterative relation"
    "\<forall> x. proper x \<longleftrightarrow> alterative x"
  shows "(proper heat \<and> \<not> proper relation) \<and> \<not> (\<forall> x. accident x \<longrightarrow> proper x)"
  using assms by blast

lemma white_surfaces_of_different_extent_can_modify_one_visual_impression_without_supplying_two_proper_senses:
  fixes small large :: "'person"
    and color :: "'person \<Rightarrow> 'kind"
    and extent impression :: "'person \<Rightarrow> nat"
  assumes "color small = color large"
    "extent small < extent large"
    "\<forall> x y. color x = color y \<longrightarrow> extent x < extent y \<longrightarrow> impression x < impression y"
  shows "(color small = color large \<and> impression small < impression large) \<and> \<not> (\<forall> x y. color x = color y \<longrightarrow> impression x = impression y)"
  using assms by (metis less_irrefl)

lemma coextensive_tactile_reception_through_the_body_can_hide_a_distinction_that_the_tongues_restricted_range_reveals:
  fixes heat moisture taste :: "'person"
    and tongue hand :: "'kind"
    and atSite :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. atSite heat p \<longleftrightarrow> atSite moisture p"
    "atSite heat hand \<and> atSite heat tongue"
    "atSite taste tongue \<and> \<not> atSite taste hand"
  shows "(atSite moisture hand \<and> atSite moisture tongue \<and> atSite taste tongue) \<and> (taste \<noteq> heat \<and> taste \<noteq> moisture)"
  using assms by metis

lemma distinct_pairs_of_tactile_contraries_can_share_a_single_unnamed_generic_object:
  fixes temperature moisture tactile :: "'kind"
    and under :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and named :: "'kind \<Rightarrow> bool"
  assumes "temperature \<noteq> moisture"
    "under temperature tactile \<and> under moisture tactile"
    "\<not> named tactile"
  shows "(\<exists> g. under temperature g \<and> under moisture g \<and> \<not> named g) \<and> \<not> (\<forall> x y g. under x g \<longrightarrow> under y g \<longrightarrow> x = y)"
  using assms by blast

lemma a_tongue_only_species_can_belong_to_touch_generically_and_differ_from_the_tactile_operations_found_in_the_hand:
  fixes tongue hand :: "'kind"
    and tastes bodilyTouch genericTouch :: "'kind \<Rightarrow> bool"
  assumes "tastes tongue \<and> bodilyTouch tongue"
    "bodilyTouch hand \<and> \<not> tastes hand"
    "\<forall> p. tastes p \<or> bodilyTouch p \<longrightarrow> genericTouch p"
  shows "(genericTouch tongue \<and> genericTouch hand) \<and> \<not> (\<forall> p. genericTouch p \<longrightarrow> tastes p) \<and> \<not> (\<forall> p. bodilyTouch p \<longrightarrow> tastes p)"
  using assms by blast

lemma tasting_sweetness_can_require_moisture_without_requiring_the_tongue_to_become_sweet:
  fixes tasting touching :: "'kind"
    and organChanges properQuality preparatory :: "'kind \<Rightarrow> bool"
  assumes "organChanges tasting \<and> preparatory tasting \<and> \<not> properQuality tasting"
    "organChanges touching \<and> properQuality touching"
  shows "(tasting \<noteq> touching \<and> preparatory tasting) \<and> \<not> (\<forall> e. organChanges e \<longrightarrow> properQuality e)"
  using assms by metis

end
