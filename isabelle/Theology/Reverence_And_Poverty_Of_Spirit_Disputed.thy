theory Reverence_And_Poverty_Of_Spirit_Disputed
  imports Fear_Charity_And_Beginnings_Disputed
begin

lemma opposition_to_a_virtue_would_exclude_a_gift_if_the_opposition_were_in_the_same_respect:
  fixes gift virtue :: "'h \<Rightarrow> bool"
    and contrary :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and fear hope :: "'h"
  assumes "virtue hope"
    "contrary fear hope"
    "\<forall> g v. gift g \<longrightarrow> virtue v \<longrightarrow> \<not> contrary g v"
  shows "\<not> gift fear"
  using assms by blast

lemma the_appeal_to_god_as_object_needs_a_rule_that_makes_every_relation_to_god_a_formal_object:
  fixes concernsGod formallyDivine theological :: "'h \<Rightarrow> bool"
    and fear :: "'h"
  assumes "concernsGod fear"
    "\<forall> h. concernsGod h \<longrightarrow> formallyDivine h"
    "\<forall> h. formallyDivine h \<longrightarrow> theological h"
  shows "theological fear"
  using assms by blast

lemma a_taxonomy_inherited_by_every_effect_from_its_source_would_make_fear_a_theological_virtue:
  fixes theological :: "'h \<Rightarrow> bool"
    and arisesFrom :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and fear love :: "'h"
  assumes "theological love"
    "arisesFrom fear love"
    "\<forall> x y. arisesFrom x y \<longrightarrow> theological y \<longrightarrow> theological x"
  shows "theological fear"
  using assms by blast

lemma remedies_with_a_common_opposite_would_be_identical_only_under_an_extra_uniqueness_rule:
  fixes opposes :: "'h \<Rightarrow> 'v \<Rightarrow> bool"
    and fear humility :: "'h"
    and pride :: "'v"
  assumes "opposes fear pride"
    "opposes humility pride"
    "\<forall> x y v. opposes x v \<longrightarrow> opposes y v \<longrightarrow> x = y"
  shows "fear = humility"
  using assms by blast

lemma the_ranking_objection_requires_every_gift_to_be_more_perfect_than_every_virtue:
  fixes gift virtue :: "'h \<Rightarrow> bool"
    and better :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and fear hope :: "'h"
  assumes "virtue hope"
    "better hope fear"
    "\<forall> g v. gift g \<longrightarrow> virtue v \<longrightarrow> better g v"
    "\<forall> x y. better x y \<longrightarrow> \<not> better y x"
  shows "\<not> gift fear"
  using assms by blast

lemma the_reading_of_isaiah_eleven_places_fear_of_the_lord_among_the_gifts:
  fixes listedByIsaiah giftOfSpirit :: "'h \<Rightarrow> bool"
    and fearOfLord :: "'h"
  assumes "listedByIsaiah fearOfLord"
    "\<forall> h. listedByIsaiah h \<longrightarrow> giftOfSpirit h"
  shows "giftOfSpirit fearOfLord"
  using assms by blast

lemma trust_in_divine_help_is_compatible_with_fearing_ones_own_withdrawal_from_it:
  fixes trustsAid fearsWithdrawal fearsDefectOfAid :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsAid person"
    "fearsWithdrawal person"
    "\<forall> p. trustsAid p \<longrightarrow> \<not> fearsDefectOfAid p"
  shows "\<exists> p. trustsAid p \<and> fearsWithdrawal p \<and> \<not> fearsDefectOfAid p"
  using assms by blast

lemma the_earlier_distinction_between_god_and_the_evil_feared_blocks_the_object_objection:
  fixes fearedAsEvil evil :: "'o \<Rightarrow> bool"
    and god :: "'o"
  assumes "\<forall> x. fearedAsEvil x \<longrightarrow> evil x"
    "\<not> evil god"
  shows "\<not> fearedAsEvil god"
  using assms by (rule the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god)

lemma a_common_origin_in_love_can_support_distinct_affective_habits:
  fixes arisesFromLove :: "'a \<Rightarrow> bool"
    and perfectedBy :: "'a \<Rightarrow> 'h"
    and first second :: "'a"
  assumes "arisesFromLove first \<and> arisesFromLove second"
    "perfectedBy first \<noteq> perfectedBy second"
  shows "\<not> (\<exists> h. \<forall> a. arisesFromLove a \<longrightarrow> perfectedBy a = h)"
  using assms by metis

lemma reverence_excludes_the_refusal_of_subjection_on_which_pride_depends:
  fixes reveres submits refusesToSubmit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "reveres person"
    "\<forall> p. reveres p \<longrightarrow> submits p"
    "\<forall> p. submits p \<longrightarrow> \<not> refusesToSubmit p"
  shows "\<not> refusesToSubmit person"
  using assms by blast

lemma the_order_of_gifts_relative_to_theological_virtues_differs_from_their_order_relative_to_moral_virtues:
  fixes principleOf :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and hope fear humility :: "'h"
  assumes "principleOf hope fear"
    "principleOf fear humility"
    "\<forall> h. \<not> principleOf h h"
  shows "hope \<noteq> fear \<and> fear \<noteq> humility"
  using assms by metis

lemma reading_augustine_without_a_qualification_would_apply_decrease_to_every_kind_of_fear:
  fixes diminishes :: "'k \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool"
    and greaterCharity :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and filial :: "'k"
    and earlier later :: "'s"
  assumes "greaterCharity later earlier"
    "\<forall> k x y. greaterCharity x y \<longrightarrow> diminishes k x y"
  shows "diminishes filial later earlier"
  using assms by blast

lemma the_chain_from_increasing_charity_through_hope_to_lower_fear_requires_a_specified_kind_of_fear:
  fixes greaterCharity greaterHope lowerFear :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> x y. greaterCharity x y \<longrightarrow> greaterHope x y"
    "\<forall> x y. greaterHope x y \<longrightarrow> lowerFear x y"
  shows "\<forall> x y. greaterCharity x y \<longrightarrow> lowerFear x y"
  using assms by blast

lemma the_union_objection_depends_on_treating_fear_as_actual_separation:
  fixes closerUnion lessSeparation lessFear :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> x y. closerUnion x y \<longrightarrow> lessSeparation x y"
    "\<forall> x y. lessSeparation x y \<longrightarrow> lessFear x y"
  shows "\<forall> x y. closerUnion x y \<longrightarrow> lessFear x y"
  using assms by blast

lemma augustines_account_of_completed_wisdom_includes_fear_in_someone_who_loves_fully:
  fixes perfectInWisdom lovesFully hasFearOfGod :: "'p \<Rightarrow> bool"
    and wise :: "'p"
  assumes "perfectInWisdom wise"
    "\<forall> p. perfectInWisdom p \<longrightarrow> lovesFully p"
    "\<forall> p. perfectInWisdom p \<longrightarrow> hasFearOfGod p"
  shows "\<exists> p. lovesFully p \<and> hasFearOfGod p"
  using assms by blast

lemma augustines_statement_regarding_penalty_allows_filial_reverence_to_grow:
  fixes strongerLove greaterFilial lessPenal :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and early late :: "'s"
  assumes "strongerLove late early"
    "\<forall> x y. strongerLove x y \<longrightarrow> greaterFilial x y"
    "\<forall> x y. strongerLove x y \<longrightarrow> lessPenal x y"
  shows "greaterFilial late early \<and> lessPenal late early"
  using assms by (rule greater_love_can_increase_fear_of_offense_while_lowering_fear_of_penalty)

lemma stronger_confidence_in_a_helper_can_make_a_person_more_concerned_about_offending_the_helper:
  fixes strongerHope moreCertainOfAid moreWaryOfOffense :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> x y. strongerHope x y \<longrightarrow> moreCertainOfAid x y"
    "\<forall> x y. moreCertainOfAid x y \<longrightarrow> moreWaryOfOffense x y"
  shows "\<forall> x y. strongerHope x y \<longrightarrow> moreWaryOfOffense x y"
  using assms by blast

lemma reverent_avoidance_of_separation_can_coexist_with_a_present_union_of_love:
  fixes unitedInLove avoidsSeparation actuallySeparated :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "unitedInLove person"
    "avoidsSeparation person"
    "\<forall> p. unitedInLove p \<longrightarrow> \<not> actuallySeparated p"
  shows "\<not> (\<forall> p. avoidsSeparation p \<longrightarrow> actuallySeparated p)"
  using assms by blast

lemma removing_every_threat_of_evil_would_remove_every_fear_only_if_all_fear_were_anxious:
  fixes blessed anticipatesEvil hasFear :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. blessed p \<longrightarrow> \<not> anticipatesEvil p"
    "\<forall> p. hasFear p \<longrightarrow> anticipatesEvil p"
  shows "\<forall> p. blessed p \<longrightarrow> \<not> hasFear p"
  using assms by blast

lemma likeness_to_god_excludes_fear_only_if_likeness_transfers_every_predicate:
  fixes likeGod fears :: "'p \<Rightarrow> bool"
    and god blessed :: "'p"
  assumes "likeGod blessed"
    "\<not> fears god"
    "\<forall> p. likeGod p \<longrightarrow> (fears p \<longleftrightarrow> fears god)"
  shows "\<not> fears blessed"
  using assms by blast

lemma the_inference_from_the_passing_of_hope_to_the_passing_of_fear_requires_a_rank_based_rule_of_persistence:
  fixes superiorTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and persists :: "'h \<Rightarrow> bool"
    and hope fear :: "'h"
  assumes "superiorTo hope fear"
    "\<not> persists hope"
    "\<forall> x y. superiorTo x y \<longrightarrow> persists y \<longrightarrow> persists x"
  shows "\<not> persists fear"
  using assms by blast

lemma the_psalms_enduring_holy_fear_requires_a_sense_capable_of_persisting:
  fixes includedInEverlasting :: "'s \<Rightarrow> bool"
    and hasHolyFear :: "'s \<Rightarrow> bool"
    and beatitude :: "'s"
  assumes "\<forall> s. includedInEverlasting s \<longrightarrow> hasHolyFear s"
    "includedInEverlasting beatitude"
  shows "hasHolyFear beatitude"
  using assms by blast

lemma the_security_in_proverbs_excludes_anxiety_while_permitting_a_reverence_free_of_danger:
  fixes secure anticipatesPenalty reveres :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "secure blessed"
    "\<forall> p. secure p \<longrightarrow> \<not> anticipatesPenalty p"
    "reveres blessed"
  shows "reveres blessed \<and> \<not> anticipatesPenalty blessed"
  using assms by (rule secure_beatitude_excludes_anxiety_while_preserving_reverence)

lemma a_creature_can_resemble_god_in_beatitude_while_remaining_subject_to_god:
  fixes resemblesGod hasSuperior :: "'p \<Rightarrow> bool"
    and god blessed :: "'p"
  assumes "resemblesGod blessed"
    "hasSuperior blessed"
    "\<not> hasSuperior god"
  shows "\<not> (\<forall> p. resemblesGod p \<longrightarrow> (hasSuperior p \<longleftrightarrow> hasSuperior god))"
  using assms by blast

lemma the_end_of_futurity_and_the_persistence_of_creaturely_dependence_have_different_consequences:
  fixes stillAwaitsBeatitude hasHope dependent persistsInReverence :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> stillAwaitsBeatitude blessed"
    "\<forall> p. hasHope p \<longrightarrow> stillAwaitsBeatitude p"
    "dependent blessed"
    "\<forall> p. dependent p \<longrightarrow> persistsInReverence p"
  shows "\<not> hasHope blessed \<and> persistsInReverence blessed"
  using assms by blast

lemma the_objection_from_matthew_assumes_an_initial_gift_cannot_correspond_to_an_act_of_perfection:
  fixes initial :: "'g \<Rightarrow> bool"
    and perfectAct :: "'b \<Rightarrow> bool"
    and corresponds :: "'g \<Rightarrow> 'b \<Rightarrow> bool"
    and fear :: "'g"
    and poverty :: "'b"
  assumes "initial fear"
    "perfectAct poverty"
    "\<forall> g b. initial g \<longrightarrow> perfectAct b \<longrightarrow> \<not> corresponds g b"
  shows "\<not> corresponds fear poverty"
  using assms by blast

lemma the_objection_picks_mourning_by_treating_restraint_of_bodily_pleasure_as_the_principal_correspondence:
  fixes restrainsBody :: "'g \<Rightarrow> bool"
    and chieflyExpressesRestraint :: "'b \<Rightarrow> bool"
    and bestMatch :: "'g \<Rightarrow> 'b \<Rightarrow> bool"
    and fear :: "'g"
    and mourning :: "'b"
  assumes "restrainsBody fear"
    "chieflyExpressesRestraint mourning"
    "\<forall> g b. restrainsBody g \<longrightarrow> chieflyExpressesRestraint b \<longrightarrow> bestMatch g b"
  shows "bestMatch fear mourning"
  using assms by blast

lemma the_argument_for_peacemaking_needs_a_rule_transferring_correspondence_from_hope_to_fear:
  fixes allied :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and fitting :: "'h \<Rightarrow> 'b \<Rightarrow> bool"
    and fear hope :: "'h"
    and peacemaking :: "'b"
  assumes "allied fear hope"
    "fitting hope peacemaking"
    "\<forall> x y b. allied x y \<longrightarrow> fitting y b \<longrightarrow> fitting x b"
  shows "fitting fear peacemaking"
  using assms by blast

lemma the_negative_inference_from_the_list_of_fruits_requires_a_fruit_for_each_corresponding_beatitude:
  fixes beatitudeOf :: "'h \<Rightarrow> 'b \<Rightarrow> bool"
    and fruitOf :: "'h \<Rightarrow> 'f \<Rightarrow> bool"
    and fear :: "'h"
  assumes "\<forall> f. \<not> fruitOf fear f"
    "\<forall> h b. beatitudeOf h b \<longrightarrow> (\<exists> f. fruitOf h f)"
  shows "\<not> (\<exists> b. beatitudeOf fear b)"
  using assms by blast

lemma augustines_reading_of_poverty_of_spirit_meets_fear_at_humility:
  fixes poorInSpirit humble fittingFear :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "poorInSpirit person"
    "\<forall> p. poorInSpirit p \<longrightarrow> humble p"
    "\<forall> p. humble p \<longrightarrow> fittingFear p"
  shows "fittingFear person"
  using assms by blast

lemma renunciation_can_be_a_way_toward_perfection_without_of_itself_being_its_completion:
  fixes renunciation ordersToPerfection completesPerfection :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "renunciation act"
    "\<forall> a. renunciation a \<longrightarrow> ordersToPerfection a"
    "\<not> completesPerfection act"
  shows "\<not> (\<forall> a. ordersToPerfection a \<longrightarrow> completesPerfection a)"
  using assms by blast

lemma reverent_subjection_directly_opposes_the_self_exaltation_excluded_by_spiritual_poverty:
  fixes reveres submits inflatesSelf :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "reveres person"
    "\<forall> p. reveres p \<longrightarrow> submits p"
    "\<forall> p. submits p \<longrightarrow> \<not> inflatesSelf p"
  shows "\<not> inflatesSelf person"
  using assms by (rule reverent_submission_can_displace_inflated_self_estimation)

lemma moving_toward_an_end_and_withdrawing_from_an_obstacle_distinguish_two_orders_of_correspondence:
  fixes pointsToEnd withdrawsFromObstacle :: "'h \<Rightarrow> bool"
    and terminal initial :: "'b \<Rightarrow> bool"
    and fitsEnd fitsBeginning :: "'h \<Rightarrow> 'b \<Rightarrow> bool"
    and hope fear :: "'h"
    and finalBeatitude poverty :: "'b"
  assumes "pointsToEnd hope"
    "withdrawsFromObstacle fear"
    "terminal finalBeatitude"
    "initial poverty"
    "\<forall> h b. pointsToEnd h \<longrightarrow> terminal b \<longrightarrow> fitsEnd h b"
    "\<forall> h b. withdrawsFromObstacle h \<longrightarrow> initial b \<longrightarrow> fitsBeginning h b"
  shows "fitsEnd hope finalBeatitude \<and> fitsBeginning fear poverty"
  using assms by blast

lemma the_moderation_of_temporal_goods_supplies_examples_among_the_fruits:
  fixes isFruit moderatesTemporalUse fittingForFear :: "'f \<Rightarrow> bool"
    and modesty :: "'f"
  assumes "isFruit modesty"
    "moderatesTemporalUse modesty"
    "\<forall> f. isFruit f \<longrightarrow> moderatesTemporalUse f \<longrightarrow> fittingForFear f"
  shows "\<exists> f. isFruit f \<and> fittingForFear f"
  using assms by blast

end
