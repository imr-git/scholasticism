theory Ones_Share_In_Beatitude_And_The_Good_Loved_In_Friendship
  imports Charity_And_Order The_Soul_And_Its_Object
begin

lemma wishing_for_ones_own_beatitude_gives_no_priority_to_ones_share_over_the_good_in_which_one_shares:
  fixes self ownBeatitude commonGood :: "'g" and wishes :: "'g \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and groundedIn prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes wish: "wishes self self ownBeatitude" and participation: "groundedIn ownBeatitude commonGood"
    and ranking: "\<And>x y. groundedIn x y \<Longrightarrow> prior y x" and asymmetric: "\<And>x y. prior x y \<Longrightarrow> \<not> prior y x"
  shows "wishes self self ownBeatitude \<and> prior commonGood ownBeatitude \<and> \<not> prior ownBeatitude commonGood \<and> ownBeatitude \<noteq> commonGood"
proof -
  have rule_order: "\<forall>x y. groundedIn x y \<longrightarrow> prior y x" using ranking by blast
  have rule_strict: "\<forall>x y. prior x y \<longrightarrow> \<not> prior y x" using asymmetric by blast
  have denied: "\<not> prior ownBeatitude commonGood"
    by (rule the_common_good_has_priority_even_for_a_participant_in_it[OF participation rule_order rule_strict])
  from denied ranking[OF participation] wish show ?thesis by auto
qed

end
