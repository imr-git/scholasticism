theory Wholeness_Measure_And_Merit_Disputed
  imports Acts_And_The_Grounds_Of_Love_Disputed
begin

lemma the_objection_from_comprehension_requires_exhaustive_knowledge_for_exhaustive_love:
  fixes comprehends exhaustsInLove :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "\<not> comprehends creature"
    "\<forall> p. exhaustsInLove p \<longrightarrow> comprehends p"
  shows "\<not> exhaustsInLove creature"
  using assms by blast

lemma the_god_greater_than_the_heart_exceeds_the_claim_of_union_on_terms_of_equal_capacity:
  fixes matchesDivineMeasure totalInThatSense :: "'h \<Rightarrow> bool"
    and heart :: "'h"
  assumes "\<not> matchesDivineMeasure heart"
    "\<forall> h. totalInThatSense h \<longrightarrow> matchesDivineMeasure h"
  shows "\<not> totalInThatSense heart"
  using assms by blast

lemma the_objection_from_divine_self_love_compares_two_acts_by_the_full_measure_of_their_object:
  fixes attainsFullMeasure :: "'a \<Rightarrow> bool"
    and degree :: "'a \<Rightarrow> 'r"
    and divine creature :: "'a"
  assumes "\<forall> a. attainsFullMeasure a \<longrightarrow> degree a = degree divine"
    "degree creature \<noteq> degree divine"
  shows "\<not> attainsFullMeasure creature"
  using assms by blast

lemma deuteronomys_command_of_the_whole_heart_directs_all_of_the_lovers_power_to_god:
  fixes powerOf directed commanded :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> f. powerOf person f \<longrightarrow> commanded person f"
    "\<forall> f. commanded person f \<longrightarrow> directed person f"
  shows "\<not> (\<exists> f. powerOf person f \<and> \<not> directed person f)"
  using assms by blast

lemma the_wholehearted_love_of_a_finite_agent_satisfies_the_subject_reading_while_the_three_objections_concern_exhaustion:
  fixes finite infiniteMeasure exhausts wholehearted :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "wholehearted act"
    "finite act"
    "\<forall> a. finite a \<longrightarrow> \<not> infiniteMeasure a"
    "\<forall> a. exhausts a \<longrightarrow> infiniteMeasure a"
  shows "wholehearted act \<and> \<not> exhausts act"
  using assms by (rule wholehearted_finite_love_does_not_exhaust_divine_lovableness)

lemma the_augustinian_triad_of_mode_species_and_order_includes_mode_in_the_goodness_of_charity:
  fixes good hasMode hasSpecies hasOrder :: "'a \<Rightarrow> bool"
    and charity :: "'a"
  assumes "good charity"
    "\<forall> a. good a \<longrightarrow> hasMode a \<and> hasSpecies a \<and> hasOrder a"
  shows "hasMode charity \<and> hasOrder charity"
  using assms by blast

lemma augustines_question_yields_a_limit_only_under_an_assumption_about_what_his_question_presupposes:
  fixes sincerelySeeksMeasure :: "'a \<Rightarrow> bool"
    and measures :: "'m \<Rightarrow> 'a \<Rightarrow> bool"
    and divineLove :: "'a"
  assumes "sincerelySeeksMeasure divineLove"
    "\<forall> a. sincerelySeeksMeasure a \<longrightarrow> (\<exists> m. measures m a)"
  shows "\<exists> m. measures m divineLove"
  using assms by blast

lemma extending_rational_measure_from_outward_service_to_interior_love_requires_the_same_scope_of_judgment:
  fixes subjectToReason measuredByReason :: "'a \<Rightarrow> bool"
    and interior exterior :: "'a"
  assumes "subjectToReason exterior"
    "subjectToReason exterior \<longrightarrow> subjectToReason interior"
    "\<forall> a. subjectToReason a \<longrightarrow> measuredByReason a"
  shows "measuredByReason interior \<and> measuredByReason exterior"
  using assms by blast

lemma bernards_without_measure_excludes_an_imposed_ceiling_above_which_more_love_is_wrong:
  fixes permissible :: "'r \<Rightarrow> bool"
    and above :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "\<forall> m. \<exists> r. permissible r \<and> above r m"
  shows "\<not> (\<exists> m. \<forall> r. permissible r \<longrightarrow> \<not> above r m)"
  using assms by blast

lemma goodness_in_the_measure_itself_and_goodness_of_what_it_measures_enter_different_relations:
  fixes measuredBy intrinsicMeasure :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity otherVirtue :: "'v"
  assumes "measuredBy otherVirtue charity"
    "intrinsicMeasure charity otherVirtue"
    "\<forall> x y. measuredBy x y \<longrightarrow> intrinsicMeasure y x \<longrightarrow> prior y x"
  shows "prior charity otherVirtue"
  using assms by blast

lemma augustines_whole_heart_measure_rules_out_willing_reservation_of_any_part_of_ones_power:
  fixes available directed intentionallyWithheld :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. available f \<longrightarrow> directed f"
    "\<forall> f. intentionallyWithheld f \<longrightarrow> \<not> directed f"
  shows "\<forall> f. available f \<longrightarrow> \<not> intentionallyWithheld f"
  using assms by blast

lemma an_external_service_can_require_rational_proportion_even_if_the_end_it_serves_exceeds_that_judgment:
  fixes means measuredByReason underCharity :: "'a \<Rightarrow> bool"
    and service interior :: "'a"
  assumes "means service"
    "\<forall> a. means a \<longrightarrow> measuredByReason a \<and> underCharity a"
    "\<not> measuredByReason interior"
  shows "(measuredByReason service \<and> underCharity service) \<and> service \<noteq> interior"
  using assms by blast

lemma the_reward_argument_from_matthew_takes_love_of_friends_to_mean_only_love_returned_for_love:
  fixes meritorious :: "'a \<Rightarrow> bool"
    and enemyLove reciprocalLove :: "'a"
  assumes "meritorious enemyLove"
    "\<not> meritorious reciprocalLove"
  shows "enemyLove \<noteq> reciprocalLove"
  using assms by blast

lemma the_objection_from_augustines_perfect_children_uses_the_degree_of_charity_as_the_measure_of_merit:
  fixes actsFromGreaterCharity meritsMore :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and enemyLove friendLove :: "'a"
  assumes "actsFromGreaterCharity enemyLove friendLove"
    "\<forall> a b. actsFromGreaterCharity a b \<longrightarrow> meritsMore a b"
  shows "meritsMore enemyLove friendLove"
  using assms by blast

lemma the_objection_from_labor_needs_increased_difficulty_to_mean_greater_merit:
  fixes moreDifficult requiresMoreLabor meritsMore :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and enemyLove friendLove :: "'a"
  assumes "moreDifficult enemyLove friendLove"
    "\<forall> a b. moreDifficult a b \<longrightarrow> requiresMoreLabor a b"
    "\<forall> a b. requiresMoreLabor a b \<longrightarrow> meritsMore a b"
  shows "meritsMore enemyLove friendLove"
  using assms by blast

lemma the_argument_from_the_better_object_takes_a_friend_as_loving_and_an_enemy_as_hating:
  fixes better :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and actToward :: "'p \<Rightarrow> 'a"
    and moreMeritorious :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and friend enemy :: "'p"
  assumes "better friend enemy"
    "\<forall> p q. better p q \<longrightarrow> moreMeritorious (actToward p) (actToward q)"
  shows "moreMeritorious (actToward friend) (actToward enemy)"
  using assms by blast

lemma matthews_rebuke_of_merely_requited_love_is_compatible_with_meritorious_love_of_a_friend_for_gods_sake:
  fixes merelyReciprocal forGod meritorious :: "'a \<Rightarrow> bool"
    and naturalCase charityCase :: "'a"
  assumes "merelyReciprocal naturalCase"
    "forGod charityCase"
    "\<forall> a. merelyReciprocal a \<longrightarrow> \<not> meritorious a"
    "\<forall> a. forGod a \<longrightarrow> meritorious a"
  shows "\<not> meritorious naturalCase \<and> meritorious charityCase"
  using assms by blast

lemma the_last_three_comparisons_in_the_article_divide_between_reason_for_love_and_object_loved:
  fixes reachesFurther moreIntense :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and enemyLove friendLove :: "'a"
  assumes "reachesFurther enemyLove friendLove"
    "moreIntense friendLove enemyLove"
    "\<forall> x y. moreIntense x y \<longrightarrow> \<not> moreIntense y x"
  shows "\<not> (\<forall> x y. reachesFurther x y \<longrightarrow> moreIntense x y)"
  using assms by (rule greater_reach_in_enemy_love_and_greater_intensity_in_friendship_can_coexist)

lemma the_argument_from_pauls_wish_requires_interpreting_his_choice_as_a_comparison_of_the_two_loves:
  fixes paulPrefers moreMeritorious :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and neighborLove divineLove :: "'a"
  assumes "paulPrefers neighborLove divineLove"
    "\<forall> a b. paulPrefers a b \<longrightarrow> moreMeritorious a b"
  shows "moreMeritorious neighborLove divineLove"
  using assms by blast

lemma the_objection_from_gods_prior_love_transfers_a_claim_about_merely_reciprocal_friendship:
  fixes lovedFirst friend receivesLesserMerit :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "lovedFirst god"
    "\<forall> p. lovedFirst p \<longrightarrow> friend p"
    "\<forall> p. friend p \<longrightarrow> receivesLesserMerit p"
  shows "receivesLesserMerit god"
  using assms by blast

lemma comparing_difficulty_alone_prefers_neighbor_love_in_the_objectors_case:
  fixes harder moreMeritorious :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and neighborLove divineLove :: "'a"
  assumes "harder neighborLove divineLove"
    "\<forall> a b. harder a b \<longrightarrow> moreMeritorious a b"
  shows "moreMeritorious neighborLove divineLove"
  using assms by blast

lemma a_ground_that_makes_another_love_meritorious_has_priority_in_the_argument_from_the_end:
  fixes meritsThrough priorInMerit :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and neighborLove divineLove :: "'a"
  assumes "meritsThrough neighborLove divineLove"
    "\<forall> a b. meritsThrough a b \<longrightarrow> priorInMerit b a"
  shows "priorInMerit divineLove neighborLove"
  using assms by blast

lemma chrysostoms_reading_of_pauls_wish_distinguishes_temporary_loss_of_enjoyment_from_rejection_of_divine_honor:
  fixes forgoesPersonalFruition seeksDivineHonor abandonsDivineLove :: "'a \<Rightarrow> bool"
    and wish :: "'a"
  assumes "forgoesPersonalFruition wish"
    "seeksDivineHonor wish"
    "\<forall> a. seeksDivineHonor a \<longrightarrow> \<not> abandonsDivineLove a"
  shows "\<exists> a. forgoesPersonalFruition a \<and> \<not> abandonsDivineLove a"
  using assms by blast

lemma loving_god_for_his_own_sake_fulfills_the_reason_missing_in_some_merely_human_friendships:
  fixes lovedForSelf :: "'p \<Rightarrow> bool"
    and groundsInGod :: "'p \<Rightarrow> bool"
    and god friend :: "'p"
  assumes "lovedForSelf god"
    "\<forall> p. p = god \<longrightarrow> lovedForSelf p \<longrightarrow> groundsInGod p"
    "\<not> groundsInGod friend"
  shows "groundsInGod god \<and> god \<noteq> friend"
  using assms by blast

lemma the_conclusion_about_difficulty_is_restricted_to_the_case_where_the_harder_act_is_also_better:
  fixes harder better moreMeritorious :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b c d :: "'a"
  assumes "harder a b \<and> better a b"
    "harder c d \<and> \<not> moreMeritorious c d"
    "\<forall> x y. harder x y \<longrightarrow> better x y \<longrightarrow> moreMeritorious x y"
  shows "moreMeritorious a b \<and> \<not> (\<forall> x y. harder x y \<longrightarrow> moreMeritorious x y)"
  using assms by blast

end
