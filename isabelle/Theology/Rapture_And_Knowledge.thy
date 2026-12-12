theory Rapture_And_Knowledge
  imports Degrees_Of_Prophecy
begin

lemma an_external_elevation_can_exceed_the_subjects_natural_mode:
  fixes extrinsicallyRaised exceedsNaturalMode ordinarySelfMotion :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "extrinsicallyRaised ascent"
    "exceedsNaturalMode ascent"
    "\<forall> e. ordinarySelfMotion e \<longrightarrow> \<not> exceedsNaturalMode e"
  shows "\<exists> e. extrinsicallyRaised e \<and> \<not> ordinarySelfMotion e"
  using assms by blast

lemma delight_in_what_is_seen_need_not_be_the_power_in_which_rapture_terminates:
  fixes intellectualVision delighted followsVision :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "intellectualVision ascent"
    "\<forall> e. intellectualVision e \<longrightarrow> followsVision e"
    "\<forall> e. followsVision e \<longrightarrow> delighted e"
  shows "intellectualVision ascent \<and> delighted ascent"
  using assms by blast

lemma pauls_ineffable_hearing_supports_an_exceptional_vision_given_the_augustinian_reading:
  fixes hearsIneffable sharesBlessedVision seesDivineEssence :: "'e \<Rightarrow> bool"
    and paul :: "'e"
  assumes "hearsIneffable paul"
    "\<forall> e. hearsIneffable e \<longrightarrow> sharesBlessedVision e"
    "\<forall> e. sharesBlessedVision e \<longrightarrow> seesDivineEssence e"
  shows "seesDivineEssence paul"
  using assms by blast

lemma vision_without_images_excludes_simultaneous_attention_to_sensed_objects:
  fixes seesEssence usesImages attendsToSenses :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "seesEssence episode"
    "\<forall> e. seesEssence e \<longrightarrow> \<not> usesImages e"
    "\<forall> e. attendsToSenses e \<longrightarrow> usesImages e"
  shows "\<not> attendsToSenses episode"
  using assms by blast

lemma suspension_of_sensory_operation_need_not_mean_cessation_of_bodily_life:
  fixes sensesSuspended soulInformsBody dead :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "sensesSuspended episode"
    "soulInformsBody episode"
    "\<forall> e. dead e \<longrightarrow> \<not> soulInformsBody e"
  shows "\<not> (\<forall> e. sensesSuspended e \<longrightarrow> dead e)"
  using assms by blast

lemma the_same_report_of_rapture_can_leave_the_bodily_state_undetermined:
  "\<not> determined_by (\<lambda>_ :: bool. True) id"
  by (rule one_unchanged_observation_cannot_determine_two_opposite_futures[where first=True and second=False], simp_all)

end
