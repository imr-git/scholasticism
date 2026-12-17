theory Anger_As_Passion_And_The_Rank_Of_Fortitude_Among_The_Cardinal_Virtues_Disputed
  imports The_End_Of_Courage_Its_Delight_And_The_Evidence_Of_Habit_Disputed
begin

lemma the_objection_to_anger_as_an_instrument_relies_on_the_inability_to_set_a_passion_aside_at_will:
  fixes immediatelyDismissible suitableInstrument :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "\<not> immediatelyDismissible movement"
    "\<forall> a. suitableInstrument a \<longrightarrow> immediatelyDismissible a"
  shows "\<not> suitableInstrument movement"
  using assms by blast

lemma senecas_claim_about_the_sufficiency_of_reason_excludes_supplementation_only_with_a_further_premise:
  fixes reasonSuffices mayUsePassion :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "reasonSuffices act"
    "\<forall> a. reasonSuffices a \<longrightarrow> \<not> mayUsePassion a"
  shows "\<not> mayUsePassion act"
  using assms by blast

lemma the_objection_from_sorrow_and_desire_requires_all_sources_of_intensity_to_be_equally_fitting:
  fixes intensifies suitable :: "'p \<Rightarrow> bool"
    and anger sorrow :: "'p"
  assumes "intensifies anger \<and> intensifies sorrow"
    "\<not> suitable sorrow"
    "\<forall> a b. intensifies a \<longrightarrow> intensifies b \<longrightarrow> suitable a \<longrightarrow> suitable b"
  shows "\<not> suitable anger"
  using assms by blast

lemma a_reasonably_ordered_movement_can_count_as_passion_in_aristotles_sense_without_counting_as_disorder:
  fixes sensitive ordered disordered :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "sensitive movement"
    "ordered movement"
    "\<forall> a. ordered a \<longrightarrow> \<not> disordered a"
  shows "\<exists> a. sensitive a \<and> \<not> disordered a"
  by (rule ordered_sensitive_movement_remains_a_passion[where ordered=ordered and movement=movement]) (use assms in auto)+

lemma the_difference_between_moderate_anger_and_disorder_limits_the_objection_from_loss_of_control:
  fixes angerPresent measuredByReason angerAsDisorder :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "angerPresent response"
    "measuredByReason response"
    "\<forall> a. angerAsDisorder a \<longrightarrow> \<not> measuredByReason a"
  shows "\<exists> a. angerPresent a \<and> \<not> angerAsDisorder a"
  by (rule reasoned_moderation_and_the_presence_of_anger_are_compatible[where measuredByReason=measuredByReason and response=response]) (use assms in auto)+

lemma an_instrument_can_be_less_perfect_than_its_principal_without_supplanting_it_as_director:
  fixes instrumentsFor lessPerfectThan :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and tool artisan :: "'p"
  assumes "instrumentsFor tool artisan"
    "lessPerfectThan tool artisan"
  shows "\<not> (\<forall> i p. instrumentsFor i p \<longrightarrow> \<not> lessPerfectThan i p)"
  using assms by blast

lemma the_object_of_a_passion_distinguishes_direct_cooperation_from_an_incidental_effect:
  fixes directlySeeks indirectlyHelps :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and desire :: "'p"
    and pleasure initiative :: "'g"
  assumes "directlySeeks desire pleasure"
    "indirectlyHelps desire initiative"
    "\<not> directlySeeks desire initiative"
  shows "directlySeeks desire pleasure \<and> \<not> (\<forall> p e. indirectlyHelps p e \<longrightarrow> directlySeeks p e)"
  using assms by blast

lemma the_objection_from_nonprincipal_passions_requires_cardinal_virtues_to_take_only_principal_passions_as_associates:
  fixes associated :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and cardinal :: "'v \<Rightarrow> bool"
    and principalPassion :: "'p \<Rightarrow> bool"
    and courage :: "'v"
    and daring :: "'p"
  assumes "associated courage daring"
    "\<not> principalPassion daring"
    "\<forall> v p. cardinal v \<longrightarrow> associated v p \<longrightarrow> principalPassion p"
  shows "\<not> cardinal courage"
  using assms by blast

lemma a_virtue_appears_directed_away_from_good_if_its_contrary_and_its_end_are_mistaken_for_the_same_object:
  fixes bearsAdversity aimedAtGood cardinal :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "bearsAdversity courage"
    "\<forall> v. bearsAdversity v \<longrightarrow> \<not> aimedAtGood v"
    "\<forall> v. cardinal v \<longrightarrow> aimedAtGood v"
  shows "\<not> cardinal courage"
  using assms by blast

lemma the_rarity_of_the_extreme_trial_excludes_cardinality_only_if_cardinality_is_measured_by_frequency:
  fixes cardinal hasFrequentExtremeMatter :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "\<not> hasFrequentExtremeMatter courage"
    "\<forall> v. cardinal v \<longrightarrow> hasFrequentExtremeMatter v"
  shows "\<not> cardinal courage"
  using assms by blast

lemma fortitude_exemplifies_the_common_condition_of_firmness_in_its_gravest_case:
  fixes holdsFirmInGravest exemplifiesCondition cardinal :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "holdsFirmInGravest courage"
    "\<forall> v. holdsFirmInGravest v \<longrightarrow> exemplifiesCondition v"
    "\<forall> v. exemplifiesCondition v \<longrightarrow> cardinal v"
  shows "cardinal courage"
  by (rule fortitude_is_cardinal_through_a_characteristic_perfection_of_firmness[where preservesFirmnessInGravestCase=holdsFirmInGravest and exemplifiesGeneralCondition=exemplifiesCondition]) (use assms in auto)+

lemma the_principal_act_of_endurance_checks_fear_which_belongs_to_the_four_principal_passions: "\<exists>v t. principal v t = Fear"
  by (rule principal_four[where p=Fear, THEN iffD2]) simp

lemma the_adversity_opposed_and_the_good_preserved_have_distinct_roles_in_the_act_of_courage:
  fixes opposes aimsAt :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and act :: "'a"
    and adversity reasonedGood :: "'g"
  assumes "opposes act adversity"
    "aimsAt act reasonedGood"
    "\<not> aimsAt act adversity"
  shows "opposes act adversity \<and> aimsAt act reasonedGood \<and> adversity \<noteq> reasonedGood"
  using assms by metis

lemma occasions_of_possible_adversity_can_be_more_frequent_than_immediate_extreme_dangers:
  fixes occasion imminent :: "'a \<Rightarrow> bool"
    and civicAct :: "'a"
  assumes "\<forall> a. imminent a \<longrightarrow> occasion a"
    "occasion civicAct"
    "\<not> imminent civicAct"
  shows "(\<forall> a. imminent a \<longrightarrow> occasion a) \<and> \<not> (\<forall> a. occasion a \<longrightarrow> imminent a)"
  using assms by blast

lemma ambroses_superiority_claim_requires_identifying_breadth_of_application_with_unqualified_rank:
  fixes widerUse outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and courage other :: "'v"
  assumes "widerUse courage other"
    "\<forall> v w. widerUse v w \<longrightarrow> outranks v w"
  shows "outranks courage other"
  using assms by blast

lemma the_greatest_difficulty_selects_the_greatest_virtue_only_under_a_difficulty_based_ranking:
  fixes harderMatter greaterVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and courage other :: "'v"
  assumes "harderMatter courage other"
    "\<forall> v w. harderMatter v w \<longrightarrow> greaterVirtue v w"
  shows "greaterVirtue courage other"
  using assms by blast

lemma the_higher_dignity_of_the_person_transfers_to_a_ranking_of_virtues_only_with_a_premise_about_their_matter:
  fixes concerns :: "'v \<Rightarrow> 'g \<Rightarrow> bool"
    and worthier :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and courage justice :: "'v"
    and person possessions :: "'g"
  assumes "concerns courage person \<and> concerns justice possessions"
    "worthier person possessions"
    "\<forall> v w g h. concerns v g \<longrightarrow> concerns w h \<longrightarrow> worthier g h \<longrightarrow> outranks v w"
  shows "outranks courage justice"
  using assms by blast

lemma ciceros_precedence_of_justice_is_supported_by_the_difference_between_constituting_order_and_preserving_it:
  fixes producesOrder preservesOrder :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice fortitude :: "'v"
  assumes "producesOrder justice"
    "preservesOrder fortitude"
    "\<forall> v w. producesOrder v \<longrightarrow> preservesOrder w \<longrightarrow> prior v w"
  shows "prior justice fortitude"
  by (rule producing_the_good_of_order_and_preserving_it_have_different_priority[where producesRightOrder=producesOrder and protectsRightOrder=preservesOrder]) (use assms in auto)+

lemma the_case_for_the_precedence_of_liberality_depends_on_the_measure_of_its_benefit_to_others:
  fixes moreUseful greater :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberality fortitude :: "'v"
  assumes "moreUseful liberality fortitude"
    "\<forall> a b. moreUseful a b \<longrightarrow> greater a b"
  shows "greater liberality fortitude"
  using assms by blast

lemma benefit_in_both_civic_and_public_affairs_establishes_a_breadth_of_application_of_fortitude:
  fixes civic publicAffair courageous :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "civic first \<and> courageous first"
    "publicAffair second \<and> courageous second"
  shows "(\<exists> a. civic a \<and> courageous a) \<and> (\<exists> a. publicAffair a \<and> courageous a)"
  using assms by blast

lemma different_rankings_by_good_and_by_difficulty_make_difficulty_alone_insufficient_to_order_the_virtues:
  fixes harder better :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and courage justice :: "'v"
  assumes "harder courage justice"
    "better justice courage"
    "\<forall> v w. better v w \<longrightarrow> \<not> better w v"
  shows "\<not> (\<forall> v w. harder v w \<longrightarrow> better v w)"
  using assms by blast

lemma steadfastness_at_the_service_of_injustice_lacks_the_ground_on_which_fortitude_is_praised:
  fixes steadfast preservesJustGood praiseworthy :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "steadfast act"
    "\<not> preservesJustGood act"
    "\<forall> a. praiseworthy a \<longrightarrow> preservesJustGood a"
  shows "steadfast act \<and> \<not> praiseworthy act"
  using assms by blast

lemma the_reply_accepting_the_fourth_argument_refers_to_the_first_contrary_on_justice:
  fixes producesOrder preservesOrder :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice fortitude :: "'v"
  assumes "producesOrder justice"
    "preservesOrder fortitude"
    "\<forall> v w. producesOrder v \<longrightarrow> preservesOrder w \<longrightarrow> prior v w"
  shows "prior justice fortitude"
  by (rule ciceros_precedence_of_justice_is_supported_by_the_difference_between_constituting_order_and_preserving_it[where producesOrder=producesOrder and preservesOrder=preservesOrder]) (use assms in auto)+

lemma particular_benefits_of_liberality_and_the_general_order_preserved_by_fortitude_allow_different_comparisons_of_use:
  fixes givesMoreParticularBenefits moreUsefulToOrder :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberality fortitude :: "'v"
  assumes "givesMoreParticularBenefits liberality fortitude"
    "moreUsefulToOrder fortitude liberality"
    "\<forall> a b. moreUsefulToOrder a b \<longrightarrow> \<not> moreUsefulToOrder b a"
  shows "givesMoreParticularBenefits liberality fortitude \<and> \<not> moreUsefulToOrder liberality fortitude"
  using assms by blast

end
