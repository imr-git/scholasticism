theory The_Lords_Hand_And_The_Lord_Himself
  imports Concrete_Predication
begin

lemma the_servant_and_the_lord_cannot_both_be_identified_by_a_merely_borrowed_title:
  fixes lord borrowed :: "'p \<Rightarrow> bool"
  assumes same: "man = son" and essential: "lord son" and limited: "\<And>p. borrowed p \<Longrightarrow> \<not> lord p"
    and participation: "borrowed servant"
  shows "(lord man \<and> \<not> borrowed man) \<and> servant \<noteq> man \<and> \<not> (\<forall>p. lord p \<longrightarrow> borrowed p)"
proof -
  have who: "lord man \<and> \<not> borrowed man" by (rule essential_lordship_excludes_a_merely_participated_title
    [where man=man and son=son and lord=lord and merely_participates=borrowed, OF same essential limited])
  from who participation show ?thesis by blast
qed

lemma augustines_earlier_usage_and_later_withdrawal_can_admit_a_qualified_defense:
  fixes earlierRecommendation :: bool
  defines "usedInEarlierWork \<equiv> True" and "recommends \<equiv> \<lambda>t. t = False \<and> earlierRecommendation" and "defensibleWhenQualified \<equiv> True"
  shows "usedInEarlierWork \<and> \<not> recommends True \<and> defensibleWhenQualified \<and>
    \<not> (defensibleWhenQualified \<longrightarrow> recommends True)"
  by (simp add: usedInEarlierWork_def recommends_def defensibleWhenQualified_def)

lemma assuming_humanity_does_not_reverse_into_a_created_hypostasis_assuming_deity:
  fixes has :: "'p \<Rightarrow> 'n \<Rightarrow> bool \<Rightarrow> bool" and assumesNature :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes eternal: "\<And>t. has son divine t" and newly: "assumesNature son human"
    and change: "\<And>p n. assumesNature p n \<Longrightarrow> \<not> has p n False \<and> has p n True"
  shows "(has son divine False \<and> \<not> has son human False \<and> has son human True) \<and> \<not> assumesNature son divine \<and> divine \<noteq> human"
  using eternal[of False] change[OF newly] change[of son divine] by auto

datatype lordly_referent = LordlyWord | LordsHand | LordsPassion
definition is_lord_of_example where "is_lord_of_example p \<longleftrightarrow> p = LordlyWord"
definition called_dominicum where "called_dominicum p \<longleftrightarrow> p \<noteq> LordlyWord"

lemma a_divine_person_and_the_lords_hand_exhibit_distinct_uses_of_derived_adjectives:
  fixes called_divine_here :: "lordly_referent \<Rightarrow> bool"
  assumes divineWord: "called_divine_here LordlyWord"
  shows "(is_lord_of_example LordlyWord \<and> called_divine_here LordlyWord \<and> \<not> called_dominicum LordlyWord) \<and>
    (called_dominicum LordsHand \<and> called_dominicum LordsPassion) \<and> \<not> (\<forall>p. called_dominicum p \<longrightarrow> is_lord_of_example p)"
proof -
  have sample: "called_dominicum LordsHand \<and> \<not> is_lord_of_example LordsHand"
    by (simp add: called_dominicum_def is_lord_of_example_def)
  have absent: "\<not> (\<forall>p. called_dominicum p \<longrightarrow> is_lord_of_example p)" using sample by blast
  from absent divineWord show ?thesis by (simp add: is_lord_of_example_def called_dominicum_def)
qed

end
