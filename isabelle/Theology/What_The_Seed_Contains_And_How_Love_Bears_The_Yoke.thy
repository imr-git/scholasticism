theory What_The_Seed_Contains_And_How_Love_Bears_The_Yoke
  imports One_End_And_The_Fulfillment_Of_Precept_And_Promise
begin

lemma one_newly_articulated_article_excludes_containment_only_if_every_contained_article_was_already_articulated:
  fixes point :: "'a"
    and gospel expresslyEarlier :: "'a \<Rightarrow> bool"
    and contained :: "bool"
  assumes "gospel point"
    "\<not> expresslyEarlier point"
    "contained \<longrightarrow> (\<forall> a. gospel a \<longrightarrow> expresslyEarlier a)"
  shows "\<not> contained"
  using assms by blast

lemma a_corresponding_figure_can_cover_the_later_confession_without_repeating_its_explicit_formulation:
  fixes point :: "'a"
    and gospel explicitEarlier :: "'a \<Rightarrow> bool"
    and figureOf :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "gospel point"
    "\<forall> a. gospel a \<longrightarrow> (\<exists> f. figureOf f a)"
    "\<not> explicitEarlier point"
  shows "(\<exists> f. figureOf f point) \<and> \<not> (\<forall> a. (\<exists> f. figureOf f a) \<longrightarrow> explicitEarlier a)"
  using assms by blast

lemma the_gloss_on_greater_gospel_commands_undermines_containment_only_under_a_size_bound_on_the_mode_of_containing:
  fixes greater lesser :: "'c"
    and exceeds inside :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "exceeds greater lesser"
    "\<forall> c d. inside c d \<longrightarrow> \<not> exceeds c d"
  shows "\<not> inside greater lesser"
  using assms by blast

lemma explicitly_forbidding_a_wrongful_movement_against_a_brother_expands_disclosure_even_when_its_substance_was_already_in_the_command:
  fixes movement :: "'a"
    and harmsInIntention underProhibition earlierExplicit laterExplicit :: "'a \<Rightarrow> bool"
  assumes "harmsInIntention movement"
    "\<forall> a. harmsInIntention a \<longrightarrow> underProhibition a"
    "\<forall> a. harmsInIntention a \<longrightarrow> laterExplicit a"
    "\<not> earlierExplicit movement"
  shows "(underProhibition movement \<and> laterExplicit movement \<and> \<not> earlierExplicit movement) \<and> \<not> (\<forall> a. underProhibition a \<longrightarrow> earlierExplicit a)"
  using assms by blast

lemma the_claim_that_a_second_giving_was_superfluous_assumes_simultaneous_possession_of_everything_contained:
  fixes holder :: "'p"
    and hasOld hasNew needsFurther :: "'p \<Rightarrow> bool"
  assumes "hasOld holder"
    "\<forall> p. hasOld p \<longrightarrow> hasNew p"
    "\<forall> p. hasNew p \<longrightarrow> \<not> needsFurther p"
  shows "\<not> needsFurther holder"
  using assms by blast

lemma a_figure_alone_can_leave_its_interpreter_in_need_of_the_explanation_provided_by_a_later_disclosure:
  fixes reader :: "'p"
    and doctrine :: "'a"
    and hasFigure knowsExplicit needsInterpretation :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "hasFigure reader doctrine"
    "\<not> knowsExplicit reader doctrine"
    "\<forall> p a. hasFigure p a \<longrightarrow> \<not> knowsExplicit p a \<longrightarrow> needsInterpretation p a"
  shows "needsInterpretation reader doctrine \<and> \<not> (\<forall> p a. hasFigure p a \<longrightarrow> knowsExplicit p a)"
  using assms by blast

lemma gregorys_isaac_and_the_cross_supply_an_instance_of_meaning_hidden_under_an_earlier_narrative:
  fixes isaac :: "'n"
    and cross :: "'e"
    and earlier :: "'n \<Rightarrow> bool"
    and discloses :: "'e \<Rightarrow> bool"
    and figures :: "'n \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "earlier isaac"
    "figures isaac cross"
    "discloses cross"
  shows "\<exists> n e. earlier n \<and> figures n e \<and> discloses e"
  using assms by blast

lemma the_ear_can_prepare_the_full_grain_before_the_grain_is_present_and_its_ripeness_can_then_be_manifest:
  fixes ear ripe :: "'s"
    and prepares containsVirtually grainPresent :: "'s \<Rightarrow> bool"
  assumes "prepares ear"
    "\<forall> s. prepares s \<longrightarrow> containsVirtually s"
    "\<not> grainPresent ear"
    "grainPresent ripe"
  shows "(containsVirtually ear \<and> \<not> grainPresent ear) \<and> grainPresent ripe \<and> ear \<noteq> ripe"
proof -
  note stage = virtual_containment_differs_from_actual_presence[where prepares=prepares and containsVirtually=containsVirtually and alreadyPresent=grainPresent and oldState=ear, OF assms(1-3)]
  from stage assms(4) show ?thesis by metis
qed

lemma a_staged_reading_of_mark_and_a_reading_about_the_growth_of_virtue_can_use_the_same_grain_without_equating_moses_and_personal_habituation:
  fixes ear :: "'i"
    and moses perseverance :: "'r"
    and historic moral :: "'i \<Rightarrow> 'r"
  assumes "historic ear = moses \<and> moral ear = perseverance"
    "moses \<noteq> perseverance"
  shows "historic ear \<noteq> moral ear \<and> historic \<noteq> moral"
  using assms by metis

lemma the_prohibition_of_deliberate_anger_may_be_harder_than_abstaining_from_the_outward_deed_for_one_who_still_desires_it:
  fixes learner :: "'p"
    and abstainsFromDeed restrainsAnger :: "'p \<Rightarrow> bool"
  assumes "abstainsFromDeed learner"
    "\<not> restrainsAnger learner"
  shows "(abstainsFromDeed learner \<and> \<not> restrainsAnger learner) \<and> \<not> (\<forall> p. abstainsFromDeed p \<longrightarrow> restrainsAnger p)"
  using assms by blast

lemma greater_difficulty_in_governing_motive_alone_does_not_establish_a_greater_number_of_material_requirements:
  fixes gospel earlier :: "'l"
    and harderWithin fewerWithout :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "harderWithin gospel earlier"
    "fewerWithout gospel earlier"
    "\<forall> x y. fewerWithout x y \<longrightarrow> \<not> fewerWithout y x"
  shows "harderWithin gospel earlier \<and> \<not> (\<forall> x y. harderWithin x y \<longrightarrow> fewerWithout y x)"
  using assms by blast

lemma the_hardships_in_second_corinthians_six_make_the_law_itself_more_burdensome_only_if_they_are_charged_to_it:
  fixes affliction :: "'a"
    and accompanies imposedByLaw onerous :: "'a \<Rightarrow> bool"
  assumes "accompanies affliction \<and> onerous affliction"
    "\<forall> a. accompanies a \<longrightarrow> imposedByLaw a"
  shows "\<exists> a. imposedByLaw a \<and> onerous a"
  using assms by blast

lemma adversity_may_be_endured_out_of_love_without_being_imposed_as_a_precept_of_the_gospel:
  fixes affliction :: "'a"
    and encountered imposed borneForLove bearable :: "'a \<Rightarrow> bool"
  assumes "encountered affliction \<and> \<not> imposed affliction"
    "borneForLove affliction"
    "\<forall> a. borneForLove a \<longrightarrow> bearable a"
  shows "(encountered affliction \<and> bearable affliction \<and> \<not> imposed affliction) \<and> \<not> (\<forall> a. encountered a \<longrightarrow> imposed a)"
  using assms by blast

lemma an_addition_of_a_safeguard_would_mean_greater_difficulty_only_on_a_rule_assigning_a_higher_cost_to_every_addition:
  fixes gospel earlier :: "'l"
    and addsSafeguard harder :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "addsSafeguard gospel earlier"
    "\<forall> x y. addsSafeguard x y \<longrightarrow> harder x y"
  shows "harder gospel earlier"
  using assms by blast

lemma an_added_safeguard_can_reduce_occasions_of_perjury_and_ease_observance_of_the_prior_command:
  fixes practice :: "'a"
    and avoidsNeedlessOath avoidsOccasion safeguardsPrecept easesObservance :: "'a \<Rightarrow> bool"
  assumes "avoidsNeedlessOath practice"
    "\<forall> x. avoidsNeedlessOath x \<longrightarrow> avoidsOccasion x"
    "\<forall> x. avoidsOccasion x \<longrightarrow> safeguardsPrecept x"
    "\<forall> x. safeguardsPrecept x \<longrightarrow> easesObservance x"
  shows "safeguardsPrecept practice \<and> easesObservance practice"
proof -
  note safeguarded = a_protective_counsel_can_fulfill_an_earlier_precept[where avoidsNeedlessOath=avoidsNeedlessOath and avoidsOccasion=avoidsOccasion and safeguardsPrecept=safeguardsPrecept and a=practice, OF assms(1-3)]
  from safeguarded assms(4) show ?thesis by blast
qed

lemma hilarys_two_burdens_identify_two_grounds_of_the_invitation_in_matthew_eleven:
  fixes laborer sinner :: "'p"
    and laborsUnderLaw burdenedBySin invited :: "'p \<Rightarrow> bool"
  assumes "laborsUnderLaw laborer"
    "burdenedBySin sinner"
    "\<forall> p. laborsUnderLaw p \<or> burdenedBySin p \<longrightarrow> invited p"
  shows "invited laborer \<and> invited sinner"
  using assms by blast

lemma fewer_external_observances_and_unequal_interior_difficulty_can_coexist_with_a_later_local_custom_that_burdens_its_observers:
  fixes earlier gospel :: "'l"
    and custom :: "'c"
    and lighterOutward harderInward :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and locallyEnforced burdensome dominical :: "'c \<Rightarrow> bool"
  assumes "lighterOutward gospel earlier"
    "harderInward gospel earlier"
    "\<forall> x y. harderInward x y \<longrightarrow> \<not> harderInward y x"
    "locallyEnforced custom \<and> burdensome custom \<and> \<not> dominical custom"
  shows "\<not> (\<forall> x y. lighterOutward x y \<longrightarrow> harderInward y x) \<and> \<not> (\<forall> c. locallyEnforced c \<longrightarrow> burdensome c \<longrightarrow> dominical c)"
proof -
  note scales = outward_burden_and_inward_difficulty_are_distinct[where lighterOutward=lighterOutward and harderInward=harderInward and oldLaw=earlier and newLaw=gospel, OF assms(1-3)]
  from scales assms(4) show ?thesis by blast
qed

end
