theory Shared_Goods_And_Recipients_Disputed
  imports Stages_And_Loss_Of_Charity_Disputed Charity_And_Its_Objects
begin

lemma different_kinds_of_fear_transfer_to_love_only_if_their_object_distinctions_are_parallel:
  fixes fearKind loveKind :: "'p \<Rightarrow> 'k"
    and god neighbor :: "'p"
  assumes "fearKind god \<noteq> fearKind neighbor"
    "\<forall> p q. loveKind p = loveKind q \<longrightarrow> fearKind p = fearKind q"
  shows "loveKind god \<noteq> loveKind neighbor"
  using assms by blast

lemma the_distinction_of_worship_and_honor_differentiates_love_only_if_its_kinds_follow_the_same_classification:
  fixes honorDue :: "'p \<Rightarrow> 'h"
    and loveKind :: "'p \<Rightarrow> 'k"
    and god neighbor :: "'p"
  assumes "honorDue god \<noteq> honorDue neighbor"
    "\<forall> p q. loveKind p = loveKind q \<longrightarrow> honorDue p = honorDue q"
  shows "loveKind god \<noteq> loveKind neighbor"
  using assms by blast

lemma the_appeal_to_jeremiah_requires_transferring_the_principal_ground_of_hope_to_every_recipient_of_love:
  fixes principalGroundOfHope charitablyLoved :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> principalGroundOfHope person"
    "\<forall> p. charitablyLoved p \<longrightarrow> principalGroundOfHope p"
  shows "\<not> charitablyLoved person"
  using assms by blast

lemma the_command_of_first_john_extends_from_the_lover_of_god_to_the_love_of_a_brother:
  fixes lovesGod obligatedToLoveBrother :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "lovesGod hearer"
    "\<forall> p. lovesGod p \<longrightarrow> obligatedToLoveBrother p"
  shows "obligatedToLoveBrother hearer"
  using assms by blast

lemma a_neighbor_and_god_can_be_loved_under_one_formal_reason:
  fixes reason :: "'a \<Rightarrow> 'r"
    and kind :: "'a \<Rightarrow> 'k"
    and divineLove neighborLove :: "'a"
  assumes "reason neighborLove = reason divineLove"
    "\<forall> a b. reason a = reason b \<longrightarrow> kind a = kind b"
  shows "kind neighborLove = kind divineLove"
  using assms by (rule love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god)

lemma a_shared_good_can_ground_one_love_while_distinct_personal_excellences_ground_distinct_honors:
  fixes commonGood :: "'p \<Rightarrow> 'g"
    and honorDue :: "'p \<Rightarrow> 'h"
    and first second :: "'p"
  assumes "commonGood first = commonGood second"
    "honorDue first \<noteq> honorDue second"
  shows "\<not> (\<forall> p q. commonGood p = commonGood q \<longrightarrow> honorDue p = honorDue q)"
  using assms by blast

lemma the_earlier_distinction_between_a_principal_end_and_a_subordinate_helper_limits_the_warning_from_jeremiah:
  fixes assistsIn :: "'h \<Rightarrow> 'g \<Rightarrow> bool"
    and orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and helper :: "'h"
    and service ultimateGood :: "'g"
  assumes "assistsIn helper service"
    "orderedTo service ultimateGood"
  shows "\<exists> g. assistsIn helper g \<and> orderedTo g ultimateGood"
  using assms by (rule a_secondary_helper_can_serve_the_same_ultimate_good)

lemma the_two_commandments_exclude_charity_as_an_object_only_if_every_loved_object_must_itself_be_god_or_neighbor:
  fixes loved isGod isNeighbor :: "'o \<Rightarrow> bool"
    and charity :: "'o"
  assumes "\<forall> x. loved x \<longrightarrow> isGod x \<or> isNeighbor x"
    "\<not> isGod charity \<and> \<not> isNeighbor charity"
  shows "\<not> loved charity"
  using assms by blast

lemma the_participation_test_applies_to_charity_as_a_recipient_only_if_everything_loved_must_receive_beatitude:
  fixes charitablyLoved receivesBeatitude :: "'o \<Rightarrow> bool"
    and habit :: "'o"
  assumes "\<forall> x. charitablyLoved x \<longrightarrow> receivesBeatitude x"
    "\<not> receivesBeatitude habit"
  shows "\<not> charitablyLoved habit"
  using assms by blast

lemma an_accident_cannot_be_a_reciprocating_friend_under_the_condition_in_the_ethics:
  fixes isFriend returnsLove :: "'o \<Rightarrow> bool"
    and charity :: "'o"
  assumes "\<not> returnsLove charity"
    "\<forall> x. isFriend x \<longrightarrow> returnsLove x"
  shows "\<not> isFriend charity"
  using assms by blast

lemma augustines_reflection_on_neighbor_love_identifies_a_further_good_that_the_lover_loves:
  fixes loves :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and person :: "'p"
    and neighbor charity :: "'o"
  assumes "loves person neighbor"
    "\<forall> p. loves p neighbor \<longrightarrow> loves p charity"
  shows "loves person neighbor \<and> loves person charity"
  using assms by blast

lemma loving_a_friends_good_does_not_add_a_third_person_to_the_twofold_command:
  fixes friends :: "'p \<Rightarrow> bool"
    and wishedFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and charity :: "'g"
  assumes "friends person"
    "wishedFor person charity"
  shows "\<exists> p. friends p \<and> wishedFor p charity"
  using assms by blast

lemma charity_as_a_good_willed_for_the_friend_is_lovable_in_that_distinct_role:
  fixes friend :: "'p \<Rightarrow> bool"
    and willsFor lovedGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and charity :: "'g"
  assumes "friend person"
    "willsFor person charity"
    "\<forall> p g. friend p \<longrightarrow> willsFor p g \<longrightarrow> lovedGood p g"
  shows "lovedGood person charity"
  using assms by (rule charity_can_be_a_good_one_wills_for_a_friend)

lemma the_reciprocity_objection_is_valid_for_friends_as_recipients_and_leaves_open_goods_wished_for_them:
  fixes recipient returnsLove goodForFriend :: "'o \<Rightarrow> bool"
    and charity :: "'o"
  assumes "\<forall> x. recipient x \<longrightarrow> returnsLove x"
    "\<not> returnsLove charity"
    "goodForFriend charity"
  shows "goodForFriend charity \<and> \<not> recipient charity"
  using assms by blast

lemma the_argument_from_wisdom_transfers_divine_love_of_creatures_to_human_charity_under_a_principle_of_imitation:
  fixes existsAsCreature belovedOfGod toBeLovedByHumans :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "existsAsCreature creature"
    "\<forall> c. existsAsCreature c \<longrightarrow> belovedOfGod c"
    "\<forall> c. belovedOfGod c \<longrightarrow> toBeLovedByHumans c"
  shows "toBeLovedByHumans creature"
  using assms by blast

lemma a_divine_vestige_qualifies_a_creature_as_a_friend_only_if_every_likeness_confers_the_same_capacity:
  fixes bearsVestige resemblesGod canShareBeatitude :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "bearsVestige creature"
    "\<forall> c. bearsVestige c \<longrightarrow> resemblesGod c"
    "\<forall> c. resemblesGod c \<longrightarrow> canShareBeatitude c"
  shows "canShareBeatitude creature"
  using assms by blast

lemma the_faith_analogy_requires_transferring_the_range_of_truth_claims_to_the_range_of_friends:
  fixes subjectOfRevealedTruth friendInCharity :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "subjectOfRevealedTruth creature"
    "\<forall> c. subjectOfRevealedTruth c \<longrightarrow> friendInCharity c"
  shows "friendInCharity creature"
  using assms by blast

lemma the_restriction_to_neighbors_excludes_an_irrational_creature_as_a_fellow_participant_on_the_articles_premise:
  fixes rationalLife neighbor friendInCharity :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "\<not> rationalLife creature"
    "\<forall> c. neighbor c \<longrightarrow> rationalLife c"
    "\<forall> c. friendInCharity c \<longrightarrow> neighbor c"
  shows "\<not> friendInCharity creature"
  using assms by blast

lemma loving_the_preservation_of_a_creature_can_be_distinguished_from_its_being_a_direct_recipient_of_friendship:
  fixes preservedForDivineHonor friendInBeatitude :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "preservedForDivineHonor creature"
    "\<not> friendInBeatitude creature"
  shows "\<not> (\<forall> c. preservedForDivineHonor c \<longrightarrow> friendInBeatitude c)"
  using assms by blast

lemma the_vestige_of_god_in_a_creature_does_not_entail_its_capacity_for_eternal_life:
  fixes divineVestige capacityForGlory :: "'c \<Rightarrow> bool"
    and creature :: "'c"
  assumes "divineVestige creature"
    "\<not> capacityForGlory creature"
  shows "\<not> (\<forall> c. divineVestige c \<longrightarrow> capacityForGlory c)"
  using assms by blast

lemma truth_about_a_creature_is_compatible_with_the_creatures_lacking_the_good_shared_by_friends_in_charity:
  assumes faith: "subjectOfTruth creature" and lim: "\<not> shares creature beatitude"
  shows "subjectOfTruth creature \<and> \<not> friends_through wishes shares beatitude human creature"
proof
  show "subjectOfTruth creature" by (rule faith)
  show "\<not> friends_through wishes shares beatitude human creature"
    by (rule lack_of_participation_blocks_friendship_in_beatitude[where shares=shares and creature=creature and beatitude=beatitude, OF lim])
qed

lemma gregorys_minimum_of_two_excludes_a_reflexive_relation_only_when_love_is_taken_as_interpersonal_friendship:
  fixes charitableRelation :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> x y. charitableRelation x y \<longrightarrow> x \<noteq> y"
  shows "\<not> charitableRelation person person"
  using assms by blast

lemma the_condition_of_distinct_reciprocating_persons_rules_out_self_friendship_in_that_restricted_sense:
  fixes friendship :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and self :: "'p"
  assumes "\<forall> x y. friendship x y \<longrightarrow> x \<noteq> y"
  shows "\<not> friendship self self"
  using assms by blast

lemma the_condemnation_of_self_love_in_second_timothy_requires_an_unrestricted_reading_to_exclude_all_self_love:
  fixes lovesSelf censured charitableSelfLove :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lovesSelf p \<longrightarrow> censured p"
    "\<forall> p. charitableSelfLove p \<longrightarrow> \<not> censured p"
    "\<forall> p. charitableSelfLove p \<longrightarrow> lovesSelf p"
  shows "\<forall> p. \<not> charitableSelfLove p"
  using assms by blast

lemma the_self_comparison_in_leviticus_can_place_ones_own_good_under_the_charitable_standard:
  fixes requiredNeighborLove requiredSelfLove :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "requiredNeighborLove hearer"
    "\<forall> p. requiredNeighborLove p \<longrightarrow> requiredSelfLove p"
  shows "requiredSelfLove hearer"
  using assms by blast

lemma gregorys_two_person_description_can_be_preserved_while_a_person_loves_their_own_good:
  fixes lovesOwnGood :: "'p \<Rightarrow> bool"
    and pairedFriends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "lovesOwnGood person"
    "\<forall> p q. pairedFriends p q \<longrightarrow> p \<noteq> q"
  shows "lovesOwnGood person \<and> \<not> pairedFriends person person"
  using assms by blast

lemma the_second_objection_shares_the_first_replies_restriction_to_interpersonal_friendship:
  fixes lovesOwnGood :: "'p \<Rightarrow> bool"
    and pairedFriends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "lovesOwnGood person"
    "\<forall> p q. pairedFriends p q \<longrightarrow> p \<noteq> q"
  shows "lovesOwnGood person \<and> \<not> pairedFriends person person"
  using assms by (rule gregorys_two_person_description_can_be_preserved_while_a_person_loves_their_own_good)

lemma censure_of_self_indulgence_does_not_exclude_willing_ones_rational_good:
  fixes willsRationalGood followsSenseAsRuler :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "willsRationalGood person"
    "\<not> followsSenseAsRuler person"
  shows "\<not> (\<forall> p. willsRationalGood p \<longrightarrow> followsSenseAsRuler p)"
  using assms by blast

end
