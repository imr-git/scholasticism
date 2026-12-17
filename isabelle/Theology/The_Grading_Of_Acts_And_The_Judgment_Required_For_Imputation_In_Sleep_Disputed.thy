theory The_Grading_Of_Acts_And_The_Judgment_Required_For_Imputation_In_Sleep_Disputed
  imports Aquinas_HumanKnowledge The_Apostolic_List_Hoseas_Marriage_And_The_Gloss_On_Mercy_Disputed
begin

lemma strength_of_sensation_cannot_by_itself_establish_the_maximum_gravity_of_a_choice:
  fixes strongerPassion graverChoice :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "strongerPassion first second"
    "\<not> graverChoice first second"
  shows "\<not> (\<forall> a b. strongerPassion a b \<longrightarrow> graverChoice a b)"
  using assms by blast

lemma pauls_language_about_ones_own_body_does_not_rank_every_harm_by_bodily_proximity:
  fixes closerToBody graverByObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "closerToBody first second"
    "\<not> graverByObject first second"
  shows "\<not> (\<forall> a b. closerToBody a b \<longrightarrow> graverByObject a b)"
  using assms by blast

lemma a_wrong_with_consequences_for_a_common_good_need_not_be_the_greatest_injury_to_that_good:
  fixes affectsCommonGood :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first other :: "'a"
  assumes "affectsCommonGood first \<and> affectsCommonGood other"
    "graver other first"
  shows "affectsCommonGood first \<and> \<not> (\<forall> a. affectsCommonGood a \<longrightarrow> \<not> graver a first)"
  using assms by blast

lemma gregorys_comparison_of_spiritual_and_bodily_faults_supplies_a_counterexample_to_an_absolute_superlative:
  fixes spiritual bodily :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "spiritual first \<and> bodily second"
    "\<forall> a b. spiritual a \<longrightarrow> bodily b \<longrightarrow> graver a b"
  shows "\<not> (\<forall> a. \<not> graver a second)"
  using assms by blast

lemma antecedent_sensory_pressure_and_the_intensity_of_a_deliberately_chosen_end_have_different_bearings_on_culpability:
  fixes diminishes manifests mitigates indicates :: "'a \<Rightarrow> bool"
    and earlier later :: "'a"
  assumes "diminishes earlier"
    "manifests later"
    "\<forall> a. diminishes a \<longrightarrow> mitigates a"
    "\<forall> a. manifests a \<longrightarrow> indicates a"
  shows "mitigates earlier \<and> indicates later"
  by (rule the_order_of_passion_to_choice_changes_its_significance[where diminishesControl=diminishes and manifestsChoice=manifests and mitigates=mitigates and indicatesIntensity=indicates and antecedent=earlier and consequent=later, OF assms])

lemma a_wrong_against_the_body_is_not_maximal_if_there_is_an_act_more_radically_opposed_to_reason:
  fixes againstOwnBody :: "'a \<Rightarrow> bool"
    and opposesReasonMore graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and bodilyWrong other :: "'a"
  assumes "againstOwnBody bodilyWrong"
    "opposesReasonMore other bodilyWrong"
    "\<forall> a b. opposesReasonMore a b \<longrightarrow> graver a b"
  shows "againstOwnBody bodilyWrong \<and> graver other bodilyWrong"
  using assms by blast

lemma the_comparison_with_homicide_and_injury_to_property_depends_on_aquinass_ranking_of_the_goods_at_stake:
  fixes graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and propertyWrong sexualWrong homicide :: "'a"
  assumes "graver sexualWrong propertyWrong"
    "graver homicide sexualWrong"
    "\<forall> a b c. graver a b \<longrightarrow> graver b c \<longrightarrow> graver a c"
  shows "graver homicide propertyWrong"
  by (rule rankings_by_kind_depend_on_the_order_of_the_goods_harmed[where graverByObject=graver and propertyWrong=propertyWrong and sexualWrong=sexualWrong and homicide=homicide, OF assms])

lemma an_omission_from_the_repeated_warning_in_ephesians_does_not_establish_unconditional_permission:
  fixes repeated coveredByWarning :: "'w \<Rightarrow> bool"
    and word :: "'w"
  assumes "\<not> repeated word"
    "coveredByWarning word"
  shows "\<not> (\<forall> w. \<not> repeated w \<longrightarrow> \<not> coveredByWarning w)"
  using assms by blast

lemma the_absence_of_a_direct_effect_on_children_leaves_open_the_kind_of_intention_a_gesture_expresses:
  fixes directlyImpairsWelfare expressesChosenEnd :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "\<not> directlyImpairsWelfare gesture"
    "expressesChosenEnd gesture"
  shows "\<not> (\<forall> a. expressesChosenEnd a \<longrightarrow> directlyImpairsWelfare a)"
  using assms by blast

lemma a_greeting_with_an_innocent_social_purpose_is_a_counterexample_to_condemning_the_gesture_in_its_own_kind:
  fixes gesture customary intention :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "gesture greeting"
    "customary greeting"
    "\<not> intention greeting"
  shows "\<exists> a. gesture a \<and> customary a \<and> \<not> intention a"
  by (rule a_gesture_in_itself_can_have_an_innocent_social_purpose[where outwardGesture=gesture and fittingSocialEnd=customary and lustfulIntention=intention and greeting=greeting, OF assms])

lemma aquinass_reading_of_adultery_in_the_heart_requires_voluntary_assent_to_the_disputed_end:
  fixes assents conforms grave :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "assents act"
    "\<forall> a. assents a \<longrightarrow> conforms a"
    "\<forall> a. conforms a \<longrightarrow> grave a"
  shows "grave act"
  by (rule consent_to_delight_can_conform_the_will_to_its_object[where consentsToDelightInGraveAct=assents and conformsToGraveObject=conforms and mortal=grave and a=act, OF assms])

lemma cyprians_rebuke_in_a_particular_context_requires_the_interpretation_of_the_end_and_circumstances:
  fixes condemnedInContext gesture :: "'a \<Rightarrow> bool"
    and criticized innocent :: "'a"
  assumes "gesture criticized \<and> condemnedInContext criticized"
    "gesture innocent \<and> \<not> condemnedInContext innocent"
  shows "(\<exists> a. gesture a \<and> condemnedInContext a) \<and> \<not> (\<forall> a. gesture a \<longrightarrow> condemnedInContext a)"
  using assms by blast

lemma dependent_items_in_the_first_pauline_list_can_be_covered_by_an_item_repeated_in_the_warning:
  fixes named covered :: "'w \<Rightarrow> bool"
    and orderedTo :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and item endWord :: "'w"
  assumes "named endWord"
    "orderedTo item endWord"
    "\<forall> x y. orderedTo x y \<longrightarrow> named y \<longrightarrow> covered x"
  shows "covered item"
  using assms by blast

lemma aquinas_locates_the_claim_of_gravity_in_the_intentionally_sought_object_of_enjoyment:
  fixes directlyHarms assents conforms grave :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> directlyHarms act"
    "assents act"
    "\<forall> a. assents a \<longrightarrow> conforms a"
    "\<forall> a. conforms a \<longrightarrow> grave a"
  shows "\<not> directlyHarms act \<and> grave act"
proof
  show "\<not> directlyHarms act" using assms(1) .
  show "grave act" by (rule consent_to_delight_can_conform_the_will_to_its_object[where consentsToDelightInGraveAct=assents and conformsToGraveObject=conforms, OF assms(2,3,4)])
qed

lemma the_objectors_conclusion_about_the_outward_kind_is_compatible_with_distinct_evaluations_of_particular_choices:
  fixes gesture fitting chosenEnd :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "gesture greeting"
    "fitting greeting"
    "\<not> chosenEnd greeting"
  shows "\<not> (\<forall> a. gesture a \<longrightarrow> fitting a \<longrightarrow> chosenEnd a)"
  using assms by blast

lemma solomons_dream_establishes_fresh_merit_in_sleep_only_if_a_sign_of_an_earlier_desire_is_a_new_meritorious_act:
  fixes showsPreviousDesire newlyMeritorious :: "'a \<Rightarrow> bool"
    and dream :: "'a"
  assumes "showsPreviousDesire dream"
    "\<not> newlyMeritorious dream"
  shows "\<not> (\<forall> a. showsPreviousDesire a \<longrightarrow> newlyMeritorious a)"
  using assms by blast

lemma the_experience_of_reasoning_in_a_dream_does_not_alone_establish_the_free_judgment_needed_for_imputation:
  fixes seemingReason freeJudgment :: "'e \<Rightarrow> bool"
    and dream :: "'e"
  assumes "seemingReason dream"
    "\<not> freeJudgment dream"
  shows "\<not> (\<forall> e. seemingReason e \<longrightarrow> freeJudgment e)"
  using assms by blast

lemma instruction_in_jobs_dream_passage_need_not_imply_a_new_culpable_choice_while_the_person_sleeps:
  fixes receivesInstruction freeJudgment :: "'e \<Rightarrow> bool"
    and dream :: "'e"
  assumes "receivesInstruction dream"
    "\<not> freeJudgment dream"
  shows "\<not> (\<forall> e. receivesInstruction e \<longrightarrow> freeJudgment e)"
  using assms by blast

lemma augustines_account_of_a_dream_image_and_its_involuntary_bodily_effect_excludes_fault_in_the_sleeping_event_itself:
  fixes sleeping free imputable :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "sleeping event"
    "\<forall> a. sleeping a \<longrightarrow> \<not> free a"
    "\<forall> a. imputable a \<longrightarrow> free a"
  shows "\<not> imputable event"
  by (rule absence_of_free_judgment_in_sleep_blocks_attribution_of_the_sleeping_event_itself[where sleepingEvent=sleeping and hasFreeJudgment=free and culpableInItself=imputable and event=event, OF assms])

lemma solomons_request_can_signify_a_prior_good_desire_without_making_sleep_the_occasion_of_new_merit:
  fixes signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and meritorious :: "'e \<Rightarrow> bool"
    and dream wakingDesire :: "'e"
  assumes "signifies dream wakingDesire"
    "meritorious wakingDesire"
    "\<not> meritorious dream"
  shows "signifies dream wakingDesire \<and> dream \<noteq> wakingDesire"
  using assms by metis

lemma limited_sensory_access_during_sleep_blocks_complete_judgment_under_the_prima_pars_account:
  fixes complete compares senses :: "'e \<Rightarrow> bool"
    and dream :: "'e"
  assumes "\<forall> e. complete e \<longrightarrow> compares e"
    "\<forall> e. compares e \<longrightarrow> senses e"
    "\<not> senses dream"
  shows "\<not> complete dream"
  by (rule suspension_of_sense_limits_complete_judgment[where perfectJudgment=complete and comparesToThings=compares and sensoryAccess=senses and dreamer=dream, OF assms])

lemma the_mind_can_receive_a_new_presentation_in_sleep_even_where_complete_judgment_is_unavailable:
  fixes apprehends complete compares senses :: "'e \<Rightarrow> bool"
    and dream :: "'e"
  assumes "apprehends dream"
    "\<forall> e. complete e \<longrightarrow> compares e"
    "\<forall> e. compares e \<longrightarrow> senses e"
    "\<not> senses dream"
  shows "apprehends dream \<and> \<not> complete dream"
proof
  show "apprehends dream" using assms(1) .
  show "\<not> complete dream" by (rule suspension_of_sense_limits_complete_judgment[where comparesToThings=compares and sensoryAccess=senses, OF assms(2,3,4)])
qed

end
