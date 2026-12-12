theory The_Good_Already_Loved_And_The_Heat_That_Prepares
  imports Moral_Virtue_Comparisons The_Good_Willed_And_Its_Beneficiary Voluntary_Assent_And_Hope_Of_Future_Merits
begin

lemma unseen_unpossessed_and_affectively_present_distinguish_three_relations_to_one_object:
  fixes objectOf :: "'v \<Rightarrow> 'o" and unseen unpossessed united :: "'v \<Rightarrow> bool" and superior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes same: "objectOf faith = god \<and> objectOf hope = god \<and> objectOf charity = god"
    and belief: "unseen faith" and awaiting: "unpossessed hope" and love: "united charity"
    and nearer: "\<And>v w. united v \<Longrightarrow> (unseen w \<or> unpossessed w) \<Longrightarrow> superior v w"
  shows "(objectOf faith = objectOf charity \<and> objectOf hope = objectOf charity) \<and>
    superior charity faith \<and> superior charity hope"
proof -
  let ?d = "\<lambda>w. unseen w \<or> unpossessed w"
  have f: "?d faith" using belief by simp
  have h: "?d hope" using awaiting by simp
  have order: "\<forall>v w. united v \<longrightarrow> ?d w \<longrightarrow> superior v w" using nearer by blast
  have rank: "superior charity faith \<and> superior charity hope"
    by (rule charity_is_nearer_to_the_object_held_in_common[where unites=united and distant="?d"
      and superior=superior and charity=charity and faith=faith and hope=hope, OF love f h order])
  from rank same show ?thesis by auto
qed

lemma the_two_modes_of_reaching_a_superior_object_reverse_the_comparison_for_a_lower_object:
  fixes inItself inKnower loveTerm knowledgeTerm :: "'o \<Rightarrow> nat"
  assumes "inKnower higher < inItself higher" "inItself lower < inKnower lower"
    "\<And>x. loveTerm x = inItself x" "\<And>x. knowledgeTerm x = inKnower x"
  shows "knowledgeTerm higher < loveTerm higher \<and> loveTerm lower < knowledgeTerm lower"
  using assms by simp

lemma disclosure_of_the_object_does_not_entail_government_of_appetitive_motion:
  "\<exists>(showsObject :: bool \<Rightarrow> bool) (regulates :: bool \<Rightarrow> bool). showsObject True \<and> regulates True \<and>
    showsObject False \<and> \<not> regulates False \<and> \<not> (\<forall>h. showsObject h \<longrightarrow> regulates h)"
  by (rule exI[where x="\<lambda>x. True"], rule exI[where x="\<lambda>p. p=True"], auto)

lemma the_love_presupposed_by_hope_does_not_yet_establish_the_love_of_friendship:
  fixes hopes desiresBenefit wishesAnotherGood refersToSelf friendship :: "'a \<Rightarrow> bool"
  assumes hope: "hopes person" and presupposes: "\<And>a. hopes a \<Longrightarrow> desiresBenefit a"
    and wish: "wishesAnotherGood person" and ownEnd: "refersToSelf person"
    and forFriend: "\<And>a. friendship a \<Longrightarrow> \<not> refersToSelf a"
  shows "desiresBenefit person \<and> \<not> friendship person"
proof -
  have distinction: "(wishesAnotherGood person \<and> \<not> friendship person) \<and>
    \<not> (\<forall>t. wishesAnotherGood t \<longrightarrow> friendship t)"
    by (rule wishing_a_friend_some_good_can_coexist_with_subordination_to_ones_own_advantage[
      where useful=person and wishesFriendGood=wishesAnotherGood and ownFurtherEnd=refersToSelf
      and perfect=friendship, OF wish ownEnd forFriend])
  from distinction presupposes[OF hope] show ?thesis by blast
qed

lemma fire_preparing_matter_for_soul_defeats_a_rank_rule_for_all_disposing_causes:
  fixes rank :: "'f \<Rightarrow> nat" and disposes :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "disposes heat soul" "rank heat < rank soul"
  shows "\<not> (\<forall>x y. disposes x y \<longrightarrow> rank y < rank x)"
proof
  assume rule: "\<forall>x y. disposes x y \<longrightarrow> rank y < rank x"
  from rule[rule_format, OF assms(1)] assms(2) show False by simp
qed

lemma successive_dispositions_are_compatible_with_charity_perfecting_the_earlier_virtues:
  "\<exists>(prepares :: nat \<Rightarrow> nat \<Rightarrow> bool) (perfects :: nat \<Rightarrow> nat \<Rightarrow> bool).
    prepares 0 1 \<and> prepares 1 2 \<and> perfects 2 0 \<and> perfects 2 1 \<and>
    (\<forall>a b. perfects a b \<longrightarrow> b < a) \<and> \<not> (\<forall>a b. prepares a b \<longrightarrow> b < a)"
  by (rule exI[where x="\<lambda>a b. b=Suc a"], rule exI[where x="\<lambda>a b. a=2 \<and> b<2"], auto)

lemma hope_can_presuppose_love_of_benefit_before_the_onset_of_friendship:
  fixes onset :: "'v \<Rightarrow> nat"
  assumes first: "onset faith < onset hope" and second: "onset hope < onset charity"
    and perfection: "better charity faith \<and> better charity hope"
    and antecedent: "\<And>t. onset hope \<le> t \<Longrightarrow> desiresBeatitude t"
  shows "(\<exists>t. onset hope \<le> t \<and> desiresBeatitude t \<and> \<not> onset charity \<le> t) \<and>
    \<not> (\<forall>t. desiresBeatitude t \<longrightarrow> onset charity \<le> t)"
proof -
  obtain t where hopes: "onset hope \<le> t" and early: "t < onset charity"
    using distinct_stages_in_the_generation_of_faith_hope_and_charity_allow_an_unformed_interval[where onset=onset and faith=faith and hope=hope and charity=charity and better=better, OF first second perfection] by blast
  have desire: "desiresBeatitude t" by (rule antecedent[OF hopes])
  from hopes early desire show ?thesis by force
qed

end
