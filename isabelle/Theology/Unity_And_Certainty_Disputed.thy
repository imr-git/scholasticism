theory Unity_And_Certainty_Disputed
  imports Faith_As_Habit_Disputed
begin

lemma separating_truth_from_every_good_would_exclude_a_truth_directed_habit_from_virtue:
  fixes virtue directedToGood directedToTruth :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "directedToTruth faith"
    "\<forall> h. directedToTruth h \<longrightarrow> \<not> directedToGood h"
    "\<forall> h. virtue h \<longrightarrow> directedToGood h"
  shows "\<not> virtue faith"
  using assms by blast

lemma a_common_threshold_for_acquired_and_infused_virtue_would_extend_the_aristotelian_exclusion:
  fixes reachesAcquiredStandard infusedVirtue :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "\<not> reachesAcquiredStandard faith"
    "\<forall> h. infusedVirtue h \<longrightarrow> reachesAcquiredStandard h"
  shows "\<not> infusedVirtue faith"
  using assms by blast

lemma treating_virtue_as_invariant_under_species_alone_would_transfer_the_failure_of_unformed_faith:
  fixes species :: "'h \<Rightarrow> 'k"
    and virtue :: "'h \<Rightarrow> bool"
    and formed unformed :: "'h"
  assumes "species formed = species unformed"
    "\<not> virtue unformed"
    "\<forall> h k. species h = species k \<longrightarrow> virtue h \<longrightarrow> virtue k"
  shows "\<not> virtue formed"
  using assms by blast

lemma reading_pauls_lists_as_disjoint_classes_would_exclude_faith_from_virtue:
  fixes listedCharism listedFruit virtue :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "listedCharism faith \<and> listedFruit faith"
    "\<forall> h. listedCharism h \<longrightarrow> \<not> virtue h"
  shows "listedFruit faith \<and> \<not> virtue faith"
  using assms by blast

lemma justification_by_faith_supports_its_classification_given_the_link_between_justification_and_virtue:
  fixes justifies virtue :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "justifies faith"
    "\<forall> h. justifies h \<longrightarrow> virtue h"
  shows "\<exists> h. justifies h \<and> virtue h"
  using assms by blast

lemma the_true_is_a_good_for_the_intellect_that_it_perfects:
  fixes ordersToTruth perfectsIntellect ordersToAGood :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "ordersToTruth faith"
    "\<forall> h. ordersToTruth h \<longrightarrow> perfectsIntellect h"
    "\<forall> h. perfectsIntellect h \<longrightarrow> ordersToAGood h"
  shows "ordersToAGood faith"
  using assms by blast

lemma divine_veracity_distinguishes_faith_from_fallible_human_conjecture:
  fixes believed trueOf :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
  assumes "\<forall> p. believed p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. ground p = firstTruth \<longrightarrow> trueOf p"
  shows "\<forall> p. \<not> trueOf p \<longrightarrow> \<not> believed p"
proof (rule faith_excludes_false[where ground=ground and first_truth=firstTruth])
  show "\<And>p. believed p \<Longrightarrow> ground p = firstTruth" using assms(1) by blast
  show "\<And>p. ground p = firstTruth \<Longrightarrow> trueOf p" using assms(2) by blast
qed

lemma members_of_one_species_can_differ_in_the_perfection_required_for_virtue:
  fixes species :: "'h \<Rightarrow> 'k"
    and perfected :: "'h \<Rightarrow> bool"
    and formed unformed :: "'h"
  assumes "species formed = species unformed"
    "perfected formed"
    "\<not> perfected unformed"
  shows "\<not> (\<forall> h k. species h = species k \<longrightarrow> perfected h \<longrightarrow> perfected k)"
  using assms by blast

lemma a_particular_charism_cannot_be_identified_with_a_gift_common_to_all_believers:
  fixes believer commonGift particularCharism :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "believer member"
    "\<forall> p. believer p \<longrightarrow> commonGift p"
    "\<not> particularCharism member"
  shows "\<not> (\<forall> p. commonGift p \<longleftrightarrow> particularCharism p)"
  using assms by blast

lemma dividing_habits_by_the_time_of_their_material_objects_would_split_faith:
  fixes treatsTemporal treatsEternal splitByObjects :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "treatsTemporal faith"
    "treatsEternal faith"
    "\<forall> h. treatsTemporal h \<longrightarrow> treatsEternal h \<longrightarrow> splitByObjects h"
  shows "splitByObjects faith"
  using assms by blast

lemma requiring_identical_tense_for_one_confession_would_separate_prophecy_and_subsequent_belief:
  fixes tense :: "'c \<Rightarrow> 't"
    and sameConfession :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and early late :: "'c"
  assumes "tense early \<noteq> tense late"
    "\<forall> x y. sameConfession x y \<longrightarrow> tense x = tense y"
  shows "\<not> sameConfession early late"
  using assms by blast

lemma one_numerical_accident_cannot_have_two_distinct_personal_subjects:
  fixes inheresIn :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "first \<noteq> second"
    "\<forall> h p q. inheresIn h p \<longrightarrow> inheresIn h q \<longrightarrow> p = q"
  shows "\<not> (\<exists> h. inheresIn h first \<and> inheresIn h second)"
  using assms by blast

lemma the_pauline_confession_of_one_faith_places_two_believers_under_one_shared_rule:
  fixes adheres :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and believer :: "'p \<Rightarrow> bool"
    and commonFaith :: "'r"
    and first second :: "'p"
  assumes "believer first \<and> believer second"
    "\<forall> p. believer p \<longrightarrow> adheres p commonFaith"
  shows "\<exists> r. adheres first r \<and> adheres second r"
  using assms by blast

lemma a_temporal_topic_can_share_the_formal_ground_of_an_eternal_topic:
  fixes temporallyLocated believed :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and event divineClaim :: "'c"
  assumes "temporallyLocated event"
    "believed event \<and> believed divineClaim"
    "\<forall> c. believed c \<longrightarrow> ground c = firstTruth"
  shows "temporallyLocated event \<and> ground event = ground divineClaim"
  using assms by metis

lemma different_tenses_can_be_related_to_one_event_without_changing_its_identity:
  fixes expects recalls :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and earlier later :: "'p"
    and incarnation :: "'e"
  assumes "expects earlier incarnation"
    "recalls later incarnation"
  shows "\<exists> e. expects earlier e \<and> recalls later e"
  using assms by blast

lemma numerical_difference_of_habits_does_not_require_a_difference_of_species:
  fixes species :: "'h \<Rightarrow> 'k"
    and first second :: "'h"
  assumes "first \<noteq> second"
    "species first = species second"
  shows "\<exists> h k. h \<noteq> k \<and> species h = species k"
  using assms by blast

lemma the_foundation_image_in_the_gloss_gives_fortitude_priority_if_foundation_has_a_single_sense:
  fixes foundationOf precedes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and fortitude faith :: "'v"
  assumes "foundationOf fortitude faith"
    "\<forall> v w. foundationOf v w \<longrightarrow> precedes v w"
  shows "precedes fortitude faith"
  using assms by blast

lemma reading_introduction_to_faith_as_absolutely_prior_would_put_hope_first:
  fixes introducesTo priorTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope faith :: "'v"
  assumes "introducesTo hope faith"
    "\<forall> v w. introducesTo v w \<longrightarrow> priorTo v w"
  shows "priorTo hope faith"
  using assms by blast

lemma regarding_every_obedient_inclination_as_the_special_virtue_would_make_it_a_prerequisite_of_faith:
  fixes believing presupposesObedientInclination presupposesSpecialVirtue :: "'a \<Rightarrow> bool"
    and assent :: "'a"
  assumes "believing assent"
    "\<forall> a. believing a \<longrightarrow> presupposesObedientInclination a"
    "\<forall> a. presupposesObedientInclination a \<longrightarrow> presupposesSpecialVirtue a"
  shows "presupposesSpecialVirtue assent"
  using assms by blast

lemma the_need_for_charity_in_a_connected_foundation_would_imply_priority_under_the_objections_rule:
  fixes suppliesFoundation priorTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity faith :: "'v"
  assumes "suppliesFoundation charity faith"
    "\<forall> v w. suppliesFoundation v w \<longrightarrow> priorTo v w"
  shows "priorTo charity faith"
  using assms by blast

lemma identifying_the_initiating_volition_with_an_act_of_charity_would_place_charity_before_faith:
  fixes precedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and habitOf :: "'a \<Rightarrow> 'h"
    and priorHabit :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and volition assent :: "'a"
  assumes "precedes volition assent"
    "\<forall> a b. precedes a b \<longrightarrow> priorHabit (habitOf a) (habitOf b)"
  shows "priorHabit (habitOf volition) (habitOf assent)"
  using assms by blast

lemma the_substance_of_what_is_hoped_for_supplies_an_inchoative_priority:
  fixes substanceOfHope beginningOfHope firstInThisOrder :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "substanceOfHope faith"
    "\<forall> h. substanceOfHope h \<longrightarrow> beginningOfHope h"
    "\<forall> h. beginningOfHope h \<longrightarrow> firstInThisOrder h"
  shows "firstInThisOrder faith"
  using assms by blast

lemma removal_of_a_particular_obstacle_can_precede_faith_without_supplying_its_universal_principle:
  fixes removesFear priorAsCondition givesObject :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "removesFear courage"
    "\<forall> v. removesFear v \<longrightarrow> priorAsCondition v"
    "\<not> givesObject courage"
  shows "\<exists> v. priorAsCondition v \<and> \<not> givesObject v"
  using assms by blast

lemma hope_for_beatitude_presupposes_belief_in_its_possibility_and_can_sustain_later_perseverance:
  fixes hopesForBeatitude believesPossible hopesAsSupport canPersevere :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "hopesForBeatitude believer"
    "\<forall> p. hopesForBeatitude p \<longrightarrow> believesPossible p"
    "hopesAsSupport believer"
    "\<forall> p. hopesAsSupport p \<longrightarrow> canPersevere p"
  shows "believesPossible believer \<and> canPersevere believer"
  using assms by blast

lemma the_special_virtue_of_obedience_presupposes_recognition_of_a_due_to_a_superior:
  fixes specialObedience recognizesDebt recognizesSuperior :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "specialObedience person"
    "\<forall> p. specialObedience p \<longrightarrow> recognizesDebt p"
    "\<forall> p. recognizesDebt p \<longrightarrow> recognizesSuperior p"
  shows "recognizesSuperior person"
  using assms by blast

lemma first_position_and_connection_to_the_rest_are_two_conditions_of_a_foundation:
  fixes firstPosition connected foundation :: "'v \<Rightarrow> bool"
    and unformedFaith :: "'v"
  assumes "firstPosition unformedFaith"
    "\<not> connected unformedFaith"
    "\<forall> v. foundation v \<longrightarrow> connected v"
  shows "\<exists> v. firstPosition v \<and> \<not> foundation v"
  using assms by blast

lemma an_antecedent_act_of_willing_does_not_imply_an_antecedent_act_of_perfected_charity:
  fixes willing formedByCharity :: "'a \<Rightarrow> bool"
    and firstMotion :: "'a"
  assumes "willing firstMotion"
    "\<not> formedByCharity firstMotion"
  shows "\<not> (\<forall> a. willing a \<longrightarrow> formedByCharity a)"
  using assms by blast

lemma measuring_certainty_by_absence_of_experienced_doubt_can_rank_science_above_faith:
  fixes admitsFeltDoubt undoubted :: "'a \<Rightarrow> bool"
    and moreCertainToUs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and science faith :: "'a"
  assumes "undoubted science"
    "admitsFeltDoubt faith"
    "\<forall> a b. undoubted a \<longrightarrow> admitsFeltDoubt b \<longrightarrow> moreCertainToUs a b"
  shows "moreCertainToUs science faith"
  using assms by blast

lemma the_rule_preferring_vision_to_hearing_would_rank_science_above_faith_if_sources_were_ignored:
  fixes throughVision throughHearing :: "'a \<Rightarrow> bool"
    and ranksHigher :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and science faith :: "'a"
  assumes "throughVision science"
    "throughHearing faith"
    "\<forall> a b. throughVision a \<longrightarrow> throughHearing b \<longrightarrow> ranksHigher a b"
  shows "ranksHigher science faith"
  using assms by blast

lemma if_greater_manifestation_meant_greater_certainty_then_understanding_would_rank_above_faith:
  fixes manifestsMore moreCertain :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and understanding faith :: "'a"
  assumes "manifestsMore understanding faith"
    "\<forall> a b. manifestsMore a b \<longrightarrow> moreCertain a b"
  shows "moreCertain understanding faith"
  using assms by blast

lemma a_judgment_grounded_in_divine_testimony_inherits_its_authoritys_upper_bound_on_certainty:
  fixes groundedInDivineWord :: "'a \<Rightarrow> bool"
    and betterGround :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "groundedInDivineWord faith"
    "\<forall> a b. groundedInDivineWord b \<longrightarrow> \<not> betterGround a b"
  shows "\<forall> a. \<not> betterGround a faith"
  using assms by blast

lemma felt_doubt_can_reflect_the_knowers_limit_without_entailing_error_in_the_authority:
  fixes limitedUnderstanding feelsDoubt fallibleSource :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "limitedUnderstanding act"
    "feelsDoubt act"
    "\<not> fallibleSource act"
  shows "\<exists> a. limitedUnderstanding a \<and> feelsDoubt a \<and> \<not> fallibleSource a"
  using assms by blast

lemma hearing_a_better_informed_witness_can_outrank_an_inexperienced_persons_own_judgment:
  fixes heard seenByOneself :: "'a \<Rightarrow> bool"
    and moreSecure :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and report impression :: "'a"
  assumes "heard report"
    "seenByOneself impression"
    "moreSecure report impression"
    "\<forall> a b. moreSecure a b \<longrightarrow> \<not> moreSecure b a"
  shows "\<not> (\<forall> a b. seenByOneself a \<longrightarrow> heard b \<longrightarrow> moreSecure a b)"
  using assms by blast

lemma superiority_in_manifestation_need_not_transfer_to_superiority_in_firmness_of_adhesion:
  fixes clearerThan firmerThan :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and understanding faith :: "'a"
  assumes "clearerThan understanding faith"
    "\<not> firmerThan understanding faith"
  shows "\<not> (\<forall> a b. clearerThan a b \<longrightarrow> firmerThan a b)"
  using assms by blast

end
