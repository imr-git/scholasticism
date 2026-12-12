theory Charity_And_Its_Objects
  imports Charity_And_Growth
begin

lemma love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god:
  fixes reason :: "'a \<Rightarrow> 'r"
    and kind :: "'a \<Rightarrow> 'k"
    and divineLove neighborLove :: "'a"
  assumes "reason neighborLove = reason divineLove"
    "\<forall> a b. reason a = reason b \<longrightarrow> kind a = kind b"
  shows "kind neighborLove = kind divineLove"
  using assms by blast

lemma charity_can_be_a_good_one_wills_for_a_friend:
  fixes friend :: "'a \<Rightarrow> bool"
    and willsGood cherishesForFriend :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'a"
    and charity :: "'g"
  assumes "friend person"
    "willsGood person charity"
    "\<forall> a g. friend a \<longrightarrow> willsGood a g \<longrightarrow> cherishesForFriend a g"
  shows "cherishesForFriend person charity"
  using assms by blast

lemma lack_of_participation_blocks_friendship_in_beatitude:
  assumes "\<not> shares creature beatitude"
  shows "\<not> friends_through wishes shares beatitude person creature"
  using assms unfolding friends_through_def by blast

lemma belonging_to_the_beloved_extends_charity_to_oneself:
  fixes belongsToGod :: "'p \<Rightarrow> bool"
    and loves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "belongsToGod person"
    "\<forall> p. belongsToGod p \<longrightarrow> loves person p"
  shows "\<exists> p. loves p p"
  using assms by blast

lemma loving_the_body_can_include_willing_its_healing:
  fixes createdForGood obstructed seeksHealing lovesCreatedBody :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "createdForGood body"
    "obstructed body"
    "\<forall> b. createdForGood b \<longrightarrow> lovesCreatedBody b"
    "\<forall> b. lovesCreatedBody b \<longrightarrow> obstructed b \<longrightarrow> seeksHealing b"
  shows "lovesCreatedBody body \<and> seeksHealing body"
  using assms by blast

lemma a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects:
  fixes capable willsBeatitude :: "'p \<Rightarrow> bool"
    and impedes opposes :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and fault :: "'f"
  assumes "capable person"
    "impedes fault person"
    "\<forall> p. capable p \<longrightarrow> willsBeatitude p"
    "\<forall> f p. impedes f p \<longrightarrow> willsBeatitude p \<longrightarrow> opposes f p"
  shows "willsBeatitude person \<and> opposes fault person"
  using assms by blast

lemma misidentifying_ones_chief_good_can_undermine_true_self_love:
  fixes seeksApparentGood damagesInnerGood rightlyLovesSelf :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "seeksApparentGood person"
    "damagesInnerGood person"
    "\<forall> p. rightlyLovesSelf p \<longrightarrow> \<not> damagesInnerGood p"
  shows "seeksApparentGood person \<and> \<not> rightlyLovesSelf person"
  using assms by blast

lemma an_enemy_still_falls_under_general_neighbor_love:
  fixes neighbor enemy lovesUnderGeneralCharity :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "enemy person"
    "neighbor person"
    "\<forall> p. neighbor p \<longrightarrow> lovesUnderGeneralCharity p"
  shows "\<exists> p. enemy p \<and> lovesUnderGeneralCharity p"
  using assms by blast

lemma common_benefits_must_reach_an_enemy_when_the_general_rule_applies:
  fixes eligible enemy receivesCommonBenefit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "eligible person"
    "enemy person"
    "\<forall> p. eligible p \<longrightarrow> receivesCommonBenefit p"
  shows "enemy person \<and> receivesCommonBenefit person"
  using assms by blast

lemma a_shared_beatitude_allows_friendship_with_angels:
  assumes "wishes human angel \<and> wishes angel human"
    "shares human beatitude" "shares angel beatitude"
  shows "friends_through wishes shares beatitude human angel"
  using assms unfolding friends_through_def by blast

lemma preserving_a_created_nature_does_not_require_friendship_in_glory:
  assumes "willsPreservation spirit" "\<not> shares spirit beatitude"
  shows "willsPreservation spirit \<and> \<not> friends_through wishes shares beatitude human spirit"
proof
  show "willsPreservation spirit" by (rule assms(1))
  show "\<not> friends_through wishes shares beatitude human spirit"
    using assms(2) by (rule lack_of_participation_blocks_friendship_in_beatitude)
qed

lemma distinct_relations_to_beatitude_distinguish_the_objects_of_charity:
  fixes source participant :: "'p \<Rightarrow> bool"
    and god neighbor :: "'p"
  assumes "source god"
    "participant neighbor"
    "\<not> source neighbor"
  shows "god \<noteq> neighbor \<and> participant neighbor"
  using assms by metis

end
