theory Aquinas_ThreeConversionsAndTheFirstMotionTowardGrace
  imports Aquinas_NaturalHappinessConfirmationAndTheFirstVision Aquinas_AngelicEnd Moral_Need_For_Grace
begin

lemma the_objectors_argument_from_natural_love_reaches_glory_only_if_the_conversion_in_question_falls_under_natural_power:
  fixes vision :: "'kind"
    and towardGod naturallyPossible needsElevation :: "'kind \<Rightarrow> bool"
  assumes "towardGod vision"
    "\<forall> g. towardGod g \<longrightarrow> naturallyPossible g"
    "\<forall> g. naturallyPossible g \<longrightarrow> \<not> needsElevation g"
  shows "naturallyPossible vision \<and> \<not> needsElevation vision"
  using assms by blast

lemma the_absence_of_an_opposing_tendency_excludes_a_need_for_help_only_under_the_objectors_account_of_difficulty:
  fixes angel :: "'person"
    and needsHelp difficult opposed :: "'person \<Rightarrow> bool"
  assumes "\<not> opposed angel"
    "\<forall> x. needsHelp x \<longrightarrow> difficult x"
    "\<forall> x. difficult x \<longrightarrow> opposed x"
  shows "\<not> difficult angel \<and> \<not> needsHelp angel"
  using assms by blast

lemma a_required_prior_preparation_of_the_same_kind_at_every_stage_excludes_any_first_stage_of_preparation:
  fixes prepares :: "'kind \<Rightarrow> bool"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. prepares t \<longrightarrow> (\<exists> s. prepares s \<and> earlier s t)"
  shows "\<not> (\<exists> t. prepares t \<and> (\<forall> s. prepares s \<longrightarrow> \<not> earlier s t))"
  using assms by blast

lemma if_an_unaided_turning_would_suffice_for_unaided_attainment_the_gratuity_of_eternal_life_excludes_the_unaided_turning:
  fixes angel :: "'person"
    and unaidedTurn unaidedLife gift :: "'person \<Rightarrow> bool"
  assumes "gift angel"
    "\<forall> x. gift x \<longrightarrow> \<not> unaidedLife x"
    "\<forall> x. unaidedTurn x \<longrightarrow> unaidedLife x"
  shows "\<not> unaidedLife angel \<and> \<not> unaidedTurn angel"
  using assms by blast

lemma the_instrumental_activity_of_fire_can_contribute_to_living_flesh_beyond_what_heating_can_produce_by_its_own_principle:
  fixes warmth flesh :: "'kind"
    and naturalToFire reachedUnderSoul :: "'kind \<Rightarrow> bool"
  assumes "naturalToFire warmth"
    "reachedUnderSoul flesh"
    "\<not> naturalToFire flesh"
  shows "warmth \<noteq> flesh \<and> (\<exists> g. reachedUnderSoul g \<and> \<not> naturalToFire g)"
  using assms by metis

lemma conversion_toward_essential_vision_requires_an_elevating_agent_even_where_the_turning_will_is_genuinely_active:
  fixes angel :: "'person"
    and turns capable helped voluntary :: "'person \<Rightarrow> bool"
  assumes "turns angel"
    "\<forall> x. turns x \<longrightarrow> capable x \<or> helped x"
    "\<not> capable angel"
    "\<forall> x. turns x \<longrightarrow> voluntary x"
  shows "(voluntary angel \<and> helped angel) \<and> \<not> (\<forall> x. turns x \<longrightarrow> capable x)"
  using conversion_to_glory_requires_grace[where angel=angel and turnsToGlory=turns and naturallySufficient=capable and helpedByGrace=helped, OF assms(2,3)] assms(1,3,4) by blast

lemma two_goods_from_one_divine_source_do_not_put_the_vision_of_that_source_within_the_angels_natural_power:
  fixes god angel :: "'person"
    and being vision :: "'kind"
    and supplies withinNature :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and natural supernatural :: "'kind \<Rightarrow> bool"
    and lovesPrinciple :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "supplies god being \<and> supplies god vision"
    "natural being \<and> supernatural vision"
    "\<forall> x g. supernatural g \<longrightarrow> \<not> withinNature x g"
    "\<forall> x. supplies god being \<longrightarrow> lovesPrinciple x god"
  shows "(lovesPrinciple angel god \<and> supplies god vision) \<and> \<not> withinNature angel vision"
  using the_source_of_all_natural_goods_and_the_giver_of_supernatural_beatitude_can_be_one_while_natural_power_is_insufficient_for_the_second_good[where god=god and angel=angel and naturalGood=being and beatitude=vision and supplies=supplies and withinNature=withinNature and natural=natural and supernatural=supernatural, OF assms(1,2,3)] assms(4) by blast

lemma an_angel_and_a_human_can_require_help_for_the_same_supernatural_end_although_only_one_has_the_added_impediment:
  fixes angel human :: "'person"
    and aboveNature impeded aidedReach difficult :: "'person \<Rightarrow> bool"
  assumes "aboveNature angel \<and> aboveNature human"
    "\<not> impeded angel \<and> impeded human"
    "aidedReach angel \<and> aidedReach human"
    "\<forall> x. aboveNature x \<longrightarrow> aidedReach x \<longrightarrow> difficult x"
  shows "(difficult angel \<and> difficult human) \<and> \<not> (\<forall> x. difficult x \<longrightarrow> impeded x)"
  using assms by blast

lemma preparation_can_be_divinely_moved_before_habitual_grace_while_merit_and_fruition_have_distinct_graced_principles:
  fixes first merit fruition :: "'kind"
    and prepares turns moved meritorious enjoys habitual perfected :: "'kind \<Rightarrow> bool"
  assumes "prepares first \<and> \<not> habitual first"
    "\<forall> x. prepares x \<longrightarrow> turns x"
    "\<forall> x. turns x \<longrightarrow> moved x"
    "meritorious merit"
    "enjoys fruition"
    "\<forall> x. meritorious x \<longrightarrow> habitual x"
    "\<forall> x. enjoys x \<longrightarrow> perfected x"
  shows "(moved first \<and> \<not> habitual first) \<and> (habitual merit \<and> perfected fruition) \<and> \<not> (\<forall> x. prepares x \<longrightarrow> habitual x)"
  proof -
    have p: "prepares first" using assms(1) by blast
    have g: "moved first" using preparation_for_grace_itself_requires_divine_motion[where a=first and prepares=prepares and turnsToGod=turns and divinelyMoved=moved, OF p assms(2,3)] .
    show ?thesis using g assms(1,4,5,6,7) by blast
  qed

end
