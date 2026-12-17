theory Aquinas_TheBeginningOfAnIntellectualLifeAndItsEndurance
  imports Aquinas_AFormWithoutMatterAndTheCauseOfItsBeing
begin

lemma the_eternity_of_the_divine_agent_would_make_the_angel_beginningless_if_the_effect_were_present_whenever_its_cause_is:
  fixes causePresent angelPresent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. causePresent t"
    "\<forall> t. causePresent t \<longrightarrow> angelPresent t"
  shows "(\<forall> t. angelPresent t) \<and> \<not> (\<exists> t. \<not> angelPresent t)"
  using assms by blast

lemma being_above_the_time_of_bodily_motion_excludes_a_beginning_only_after_every_succession_is_identified_with_that_time:
  fixes angel :: "'person"
    and begins subjectToMeasuredTime :: "'person \<Rightarrow> bool"
  assumes "\<not> subjectToMeasuredTime angel"
    "\<forall> x. begins x \<longrightarrow> subjectToMeasuredTime x"
  shows "\<not> begins angel"
  using assms by blast

lemma inseparable_truth_supports_an_argument_against_the_death_of_its_rational_subject_without_already_supplying_a_beginningless_subject:
  fixes mind :: "'person"
    and truth :: "'kind"
    and perishes :: "'person \<Rightarrow> bool"
    and ceases necessarilyTrue :: "'kind \<Rightarrow> bool"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bears mind truth"
    "necessarilyTrue truth"
    "\<forall> q. necessarilyTrue q \<longrightarrow> \<not> ceases q"
    "\<forall> x q. bears x q \<longrightarrow> perishes x \<longrightarrow> ceases q"
  shows "\<not> perishes mind \<and> \<not> ceases truth"
  using assms by blast

lemma transferring_both_backward_and_forward_duration_from_truth_goes_beyond_the_intellectual_sign_of_incorruptibility:
  fixes mind :: "'person"
    and truth :: "'kind"
    and timeless :: "'kind \<Rightarrow> bool"
    and apprehends aboveTimeInAct :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intrinsicDecay hasBeginning :: "'person \<Rightarrow> bool"
  assumes "timeless truth"
    "apprehends mind truth"
    "\<forall> x q. timeless q \<longrightarrow> apprehends x q \<longrightarrow> aboveTimeInAct x q"
    "\<forall> x q. aboveTimeInAct x q \<longrightarrow> \<not> intrinsicDecay x"
    "hasBeginning mind"
  shows "(aboveTimeInAct mind truth \<and> \<not> intrinsicDecay mind) \<and> \<not> (\<forall> x. \<not> intrinsicDecay x \<longrightarrow> \<not> hasBeginning x)"
  using the_timelessness_of_an_intelligible_object_supports_the_sign_from_operation_only_with_a_bridge_to_the_agents_mode_of_being[where mind=mind and truth=truth and timeless=timeless and apprehends=apprehends and aboveTimeInAct=aboveTimeInAct and intrinsicDecay=intrinsicDecay] assms by blast

lemma the_angel_already_counted_among_the_works_falls_under_the_temporal_claim_read_in_proverbs_about_begotten_wisdom:
  fixes wisdom angel :: "'person"
    and work :: "'person \<Rightarrow> bool"
    and priorTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "work angel"
    "\<forall> x. work x \<longrightarrow> priorTo wisdom x"
    "\<forall> x. \<not> priorTo x x"
  shows "priorTo wisdom angel \<and> wisdom \<noteq> angel"
  using assms by metis

lemma the_revealed_exclusion_of_any_beginningless_creature_and_the_distinctness_of_angels_apply_without_a_demonstration_of_the_first_instant:
  fixes god angel :: "'person"
    and claim :: "'kind"
    and isAngel eternal :: "'person \<Rightarrow> bool"
    and essence necessaryWill demonstrated revealed holds :: "'kind \<Rightarrow> bool"
  assumes "isAngel angel"
    "\<forall> x. eternal x \<longrightarrow> x = god"
    "\<forall> x. isAngel x \<longrightarrow> x \<noteq> god"
    "\<forall> p. demonstrated p \<longrightarrow> essence p \<or> necessaryWill p"
    "\<not> essence claim"
    "\<not> necessaryWill claim"
    "revealed claim"
    "holds claim \<longleftrightarrow> \<not> eternal angel"
  shows "(holds claim \<and> \<not> eternal angel) \<and> (revealed claim \<and> \<not> demonstrated claim)"
  using angels_are_not_beginningless[where god=god and angel=isAngel and eternal=eternal] the_temporal_beginning_is_received_in_faith[where beginning=claim and fromEssence=essence and fromNecessaryWill=necessaryWill and demonstrated=demonstrated and revealed=revealed] assms by blast

lemma the_temporal_sense_of_from_nothing_in_this_profession_adds_something_to_the_absence_of_matter:
  fixes spirit :: "'person"
    and material :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> m. \<not> material spirit m"
    "\<forall> t. existsAt spirit t"
  shows "(\<not> (\<exists> m. material spirit m)) \<and> \<not> ((\<not> (\<exists> m. material spirit m)) \<longrightarrow> (\<exists> t. \<not> existsAt spirit t))"
  using excluding_a_prior_material_yields_a_temporal_beginning_only_with_an_additional_reading_of_from_nothing[where world=spirit and fromMaterial=material and existsAt=existsAt] assms by blast

lemma a_standing_decree_can_fix_a_first_stage_for_the_effect_without_a_change_in_the_decree:
  fixes first earlier later :: "nat"
    and existsAt :: "nat \<Rightarrow> bool"
  assumes "earlier < first"
    "first \<le> later"
    "\<forall> n. existsAt n \<longleftrightarrow> first \<le> n"
  shows "(\<not> existsAt earlier \<and> existsAt later) \<and> \<not> (\<forall> n. existsAt n)"
  using assms by auto

lemma successive_operations_of_a_spirit_need_not_be_spatial_traversals_or_periods_of_the_heavens:
  fixes first later :: "'kind"
    and precedes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and spatial :: "'kind \<Rightarrow> bool"
  assumes "precedes first later"
    "\<forall> a. \<not> precedes a a"
    "\<not> spatial first \<and> \<not> spatial later"
  shows "first \<noteq> later \<and> (precedes first later \<and> \<not> (\<forall> a b. precedes a b \<longrightarrow> spatial a \<or> spatial b))"
  using assms by metis

lemma a_life_that_begins_at_a_given_stage_and_thence_endures_has_no_later_cessation_without_extending_backward_to_every_stage:
  fixes first earlier :: "nat"
    and lives :: "nat \<Rightarrow> bool"
  assumes "earlier < first"
    "\<forall> n. lives n \<longleftrightarrow> first \<le> n"
  shows "(\<forall> m n. lives m \<longrightarrow> m \<le> n \<longrightarrow> lives n) \<and> (lives first \<and> \<not> lives earlier)"
  using assms by auto

end
