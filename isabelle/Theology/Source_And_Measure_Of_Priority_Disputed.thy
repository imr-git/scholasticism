theory Source_And_Measure_Of_Priority_Disputed
  imports Mercy_Fellowship_And_Kinds_Of_Love_Disputed Charity_And_Order
begin

lemma the_analogy_with_another_virtue_needs_a_uniformity_assumption_about_order:
  fixes virtue ordered :: "'h \<Rightarrow> bool"
    and charity other :: "'h"
  assumes "virtue charity \<and> virtue other"
    "\<not> ordered other"
    "\<forall> a b. virtue a \<longrightarrow> virtue b \<longrightarrow> ordered a \<longrightarrow> ordered b"
  shows "\<not> ordered charity"
  using assms by blast

lemma uniform_assent_under_first_truth_would_transfer_to_love_only_if_the_two_habits_shared_the_relevant_measure:
  fixes hasInternalRanking :: "'h \<Rightarrow> bool"
    and faith charity :: "'h"
    and sameRankingPrinciple :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "\<not> hasInternalRanking faith"
    "sameRankingPrinciple charity faith"
    "\<forall> a b. sameRankingPrinciple a b \<longrightarrow> hasInternalRanking a \<longrightarrow> hasInternalRanking b"
  shows "\<not> hasInternalRanking charity"
  using assms by blast

lemma attributing_order_to_the_orderer_alone_would_exclude_order_in_a_habit_of_will:
  fixes activelyOrders hasOrder :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "\<not> activelyOrders charity"
    "\<forall> h. hasOrder h \<longrightarrow> activelyOrders h"
  shows "\<not> hasOrder charity"
  using assms by blast

lemma the_song_of_songs_supplies_a_speaker_in_whom_charity_is_ordered:
  fixes kingOrdersLoveIn hasOrderedCharity :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "kingOrdersLoveIn speaker"
    "\<forall> p. kingOrdersLoveIn p \<longrightarrow> hasOrderedCharity p"
  shows "\<exists> p. hasOrderedCharity p"
  using assms by blast

lemma charitys_relation_to_the_last_end_supplies_a_first_principle_in_the_order_of_action:
  fixes aimsAt relatedToPrinciple :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and ultimate :: "'e \<Rightarrow> bool"
    and charity :: "'h"
    and endGood :: "'e"
  assumes "aimsAt charity endGood"
    "ultimate endGood"
    "\<forall> h e. aimsAt h e \<longrightarrow> ultimate e \<longrightarrow> relatedToPrinciple h e"
  shows "\<exists> e. ultimate e \<and> relatedToPrinciple charity e"
  using assms by blast

lemma faith_can_order_a_creaturely_topic_to_god_while_both_topics_share_the_first_truth_as_ground:
  fixes believed aboutGod orderedToGod :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and primary secondary :: "'c"
  assumes "\<forall> p. believed p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. believed p \<longrightarrow> aboutGod p \<or> orderedToGod p"
    "believed primary"
    "believed secondary"
    "\<not> aboutGod secondary"
  shows "ground primary = ground secondary \<and> orderedToGod secondary"
proof (rule one_ground_many_topics[where believed=believed and about_god=aboutGod and first_truth=firstTruth])
  show "\<And>p. believed p \<Longrightarrow> ground p = firstTruth" using assms(1) by blast
  show "\<And>p. believed p \<Longrightarrow> aboutGod p \<or> orderedToGod p" using assms(2) by blast
  show "believed primary" using assms(3) .
  show "believed secondary" using assms(4) .
  show "\<not> aboutGod secondary" using assms(5) .
qed

lemma reason_can_order_an_appetite_that_is_itself_the_recipient_of_order:
  fixes orders :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and exercisesCharity :: "'f \<Rightarrow> bool"
    and reason will :: "'f"
  assumes "orders reason will"
    "exercisesCharity will"
    "reason \<noteq> will"
  shows "\<exists> f. exercisesCharity f \<and> (\<exists> g. g \<noteq> f \<and> orders g f)"
  using assms by blast

lemma a_visibility_ranking_yields_a_ranking_of_lovability_only_if_sight_is_its_measure:
  fixes moreVisible moreLovable :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "moreVisible neighbor god"
    "\<forall> p q. moreVisible p q \<longrightarrow> moreLovable p q"
  shows "moreLovable neighbor god"
  using assms by blast

lemma greater_similarity_to_a_neighbor_leads_to_the_objections_conclusion_only_on_a_monotone_reading_of_sirach:
  fixes resemblesMore oughtLoveMore :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human neighbor god :: "'p"
  assumes "resemblesMore human neighbor god"
    "\<forall> a b c. resemblesMore a b c \<longrightarrow> oughtLoveMore a b c"
  shows "oughtLoveMore human neighbor god"
  using assms by blast

lemma the_presence_of_the_same_god_gives_equal_priority_only_if_priority_depends_solely_on_the_divine_substance_present:
  fixes presentIn :: "'a \<Rightarrow> 'g"
    and priority :: "'a \<Rightarrow> 'r"
    and divineLove neighborLove :: "'a"
  assumes "presentIn divineLove = presentIn neighborLove"
    "\<forall> a b. presentIn a = presentIn b \<longrightarrow> priority a = priority b"
  shows "priority divineLove = priority neighborLove"
  using assms by blast

lemma a_conflict_of_allegiances_in_luke_gives_the_ground_for_priority_within_the_reading:
  fixes yieldsFor prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative god :: "'p"
  assumes "yieldsFor relative god"
    "\<forall> x y. yieldsFor x y \<longrightarrow> prior y x"
  shows "prior god relative"
  using assms by blast

lemma the_first_occasion_for_love_can_differ_from_the_greater_reason_for_love:
  fixes encounteredBefore betterGround :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "encounteredBefore neighbor god"
    "betterGround god neighbor"
    "\<forall> x y. betterGround x y \<longrightarrow> \<not> betterGround y x"
  shows "\<not> (\<forall> x y. encounteredBefore x y \<longrightarrow> betterGround x y)"
  using assms by blast

lemma two_neighbors_can_resemble_one_another_through_a_perfection_each_receives_from_one_source:
  fixes receives :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and resemblesBy :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and one other god :: "'p"
    and good :: "'g"
  assumes "receives one god good"
    "receives other god good"
    "\<forall> x y s g. receives x s g \<longrightarrow> receives y s g \<longrightarrow> resemblesBy x y g"
  shows "\<exists> g. receives one god g \<and> receives other god g \<and> resemblesBy one other g"
  using assms by blast

lemma the_essential_possession_of_goodness_and_its_participation_supply_different_modes:
  fixes essential participant :: "'p \<Rightarrow> bool"
    and god neighbor :: "'p"
  assumes "essential god"
    "participant neighbor"
    "\<forall> x. participant x \<longrightarrow> \<not> essential x"
  shows "essential god \<and> \<not> essential neighbor"
  using assms by blast

lemma the_self_friendship_argument_uses_the_priority_of_a_cause_for_its_effect:
  fixes derivesFrom higher :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and divineLove selfLove :: "'l"
  assumes "derivesFrom divineLove selfLove"
    "\<forall> x y. derivesFrom x y \<longrightarrow> higher y x"
  shows "higher selfLove divineLove"
  using assms by blast

lemma treating_the_self_as_the_reason_for_every_loved_good_yields_the_objections_priority:
  fixes loved :: "'g \<Rightarrow> bool"
    and forSakeOf prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and own divine :: "'g"
  assumes "loved divine"
    "\<forall> g. loved g \<longrightarrow> forSakeOf g own"
    "\<forall> x y. forSakeOf x y \<longrightarrow> prior y x"
  shows "prior own divine"
  using assms by blast

lemma two_identifications_of_degree_equate_love_of_god_and_self_love_in_the_objection:
  fixes loveOfGod desireForFruition selfLove :: "'r"
  assumes "loveOfGod = desireForFruition"
    "desireForFruition = selfLove"
  shows "loveOfGod = selfLove"
  using assms by simp

lemma augustines_end_of_self_love_has_priority_when_the_end_gives_the_reason_for_loving:
  fixes lovedFor prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person god :: "'p"
  assumes "lovedFor person god"
    "\<forall> a b. lovedFor a b \<longrightarrow> prior b a"
  shows "prior god person"
  using assms by blast

lemma a_rule_about_particular_friends_does_not_apply_by_itself_to_the_common_source:
  fixes particular :: "'p \<Rightarrow> bool"
    and arisesFromSelf :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "\<not> particular god"
    "\<forall> p. particular p \<longrightarrow> arisesFromSelf p"
  shows "(\<forall> p. particular p \<longrightarrow> arisesFromSelf p) \<and> \<not> (particular god \<and> arisesFromSelf god)"
  using assms by blast

lemma a_parts_good_can_be_ordered_to_the_common_good_that_benefits_it:
  fixes benefits orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and common individual :: "'g"
  assumes "benefits common individual"
    "orderedTo individual common"
    "\<forall> x y. orderedTo x y \<longrightarrow> \<not> orderedTo y x"
  shows "benefits common individual \<and> \<not> orderedTo common individual"
  using assms by blast

lemma wishing_to_enjoy_the_divine_good_and_loving_that_good_as_a_friend_have_distinct_measures:
  fixes greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and divineGood enjoyedShare :: "'g"
    and loveOfFriendship loveOfDesire :: "'g \<Rightarrow> bool"
  assumes "loveOfFriendship divineGood"
    "loveOfDesire enjoyedShare"
    "greater divineGood enjoyedShare"
  shows "\<exists> a b. loveOfFriendship a \<and> loveOfDesire b \<and> greater a b"
  using assms by blast

end
