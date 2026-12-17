theory The_Good_Willed_And_Its_Beneficiary
  imports Moral_Love
begin

lemma willing_something_good_for_oneself_still_has_both_termini:
  fixes wills :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and asGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and forWhom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes care: "wills lover gift lover"
    and object: "\<forall>p g q. wills p g q \<longrightarrow> asGood p g"
    and recipient: "\<forall>p g q. wills p g q \<longrightarrow> forWhom p q"
  shows "asGood lover gift \<and> forWhom lover lover \<and> (\<exists>g. wills lover g lover)"
proof -
  have both: "asGood lover gift \<and> forWhom lover lover"
    by (rule willing_good_for_another_has_two_terms[where willsFor=wills and asGood=asGood and asBeneficiary=forWhom and lover=lover and friend=lover and gift=gift, OF care object recipient])
  with care show ?thesis by blast
qed

lemma both_roles_of_love_can_be_present_without_a_settled_habit_or_desire_for_an_absent_good:
  fixes wills :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and friendship :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and present desiredAsAbsent :: "'g \<Rightarrow> bool"
  assumes "wills giver health friend" "\<not> friendship giver friend"
    "present health" "\<And>g. desiredAsAbsent g \<Longrightarrow> \<not> present g"
  shows "(\<exists>g. wills giver g friend) \<and> (\<exists>p. wills giver health p) \<and>
    \<not> friendship giver friend \<and> \<not> desiredAsAbsent health"
  using assms by blast

lemma sweet_and_dry_wine_distinguish_the_reason_for_desire_from_friendship:
  fixes sweet desired reciprocates friend :: "'a \<Rightarrow> bool"
  assumes "sweet sweetWine" "\<not> sweet dryWine" "\<And>x. desired x \<longleftrightarrow> sweet x"
    "\<not> reciprocates sweetWine" "\<And>x. friend x \<Longrightarrow> reciprocates x"
  shows "(desired sweetWine \<and> \<not> desired dryWine) \<and>
    (\<not> friend sweetWine \<and> \<not> (\<forall>x. desired x \<longrightarrow> friend x))"
  using assms by blast

lemma a_change_of_benefit_can_preserve_the_beneficiary_and_the_ground_of_willing:
  fixes willsFor asGoodFor :: "'g \<Rightarrow> 'p \<Rightarrow> bool" and beneficiary :: "'p \<Rightarrow> bool"
  assumes "first \<noteq> nextGift" "willsFor first friend \<and> willsFor nextGift friend"
    "\<And>g p. willsFor g p \<Longrightarrow> beneficiary p \<and> asGoodFor g p"
  shows "beneficiary friend \<and> (\<exists>g h. g \<noteq> h \<and> asGoodFor g friend \<and> asGoodFor h friend)"
  using assms by blast

lemma wishing_a_friend_some_good_can_coexist_with_subordination_to_ones_own_advantage:
  fixes wishesFriendGood ownFurtherEnd perfect :: "'t \<Rightarrow> bool"
  assumes "wishesFriendGood useful" "ownFurtherEnd useful" "\<And>t. perfect t \<Longrightarrow> \<not> ownFurtherEnd t"
  shows "(wishesFriendGood useful \<and> \<not> perfect useful) \<and> \<not> (\<forall>t. wishesFriendGood t \<longrightarrow> perfect t)"
  using assms by blast

lemma the_good_considered_as_anothers_presupposes_a_bearer_of_goodness:
  fixes goodFor existsIn :: "'g \<Rightarrow> 'p \<Rightarrow> bool" and hasBeing hasGoodness :: "'p \<Rightarrow> bool"
  assumes "\<And>x p. goodFor x p \<Longrightarrow> existsIn x p" "\<And>x p. existsIn x p \<Longrightarrow> hasBeing p"
    "\<And>p. hasBeing p \<longleftrightarrow> hasGoodness p"
  shows "(\<forall>p. goodFor g p \<longrightarrow> hasGoodness p) \<and> ((\<not> (\<exists>p. hasGoodness p)) \<longrightarrow> \<not> (\<exists>p. goodFor g p))"
  using assms by blast

end
