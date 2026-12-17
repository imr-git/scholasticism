theory Friendship_With_God_On_The_Way_And_In_Fruition
  imports Voluntary_Assent_And_Hope_Of_Future_Merits Lombard_Faith_In_The_Mediator_And_Hope_Arguments
begin

lemma natural_love_alone_does_not_warrant_the_ascription_of_charity:
  assumes "natural p" "\<not> directedToBeatitude p" "\<And>x. charity x \<Longrightarrow> directedToBeatitude x"
  shows "natural p \<and> \<not> charity p \<and> \<not> (\<forall>x. natural x \<longrightarrow> charity x)"
  using assms by blast

lemma reciprocal_love_and_shared_life_explain_the_two_attitudes_of_the_wayfarer:
  assumes journey: "onWay traveller" and love: "charity traveller"
    and friend: "\<And>x. charity x \<Longrightarrow> reciprocal x \<and> begun x"
    and recognition: "\<And>x. onWay x \<Longrightarrow> reciprocal x \<and> begun x \<Longrightarrow> believesPossible x"
    and reliance: "\<And>x. onWay x \<Longrightarrow> reciprocal x \<and> begun x \<Longrightarrow> expectsOwn x"
    and future: "\<And>x. expectsOwn x \<Longrightarrow> hopes x"
  shows "reciprocal traveller \<and> begun traveller \<and> believesPossible traveller \<and> hopes traveller"
proof -
  have attitudes: "believesPossible traveller \<and> hopes traveller"
    apply (rule friendship_with_god_presupposes_faith_and_hope_in_this_life[where
      charity="\<lambda>p. onWay p \<and> charity p" and fellowship="\<lambda>p. onWay p \<and> reciprocal p \<and> begun p"
      and believes=believesPossible and hopes=hopes and wayfarer=traveller])
    using assms by blast+
  with love friend show ?thesis by blast
qed

lemma faith_and_hope_follow_from_two_distinct_premises_in_the_counterauthority:
  assumes "charity" "charity \<Longrightarrow> pleases" "pleases \<Longrightarrow> faith" "charity \<Longrightarrow> hope"
  shows "faith \<and> hope" using assms by blast

lemma being_the_root_of_perfection_is_compatible_with_requiring_the_gifts_it_perfects:
  assumes "faith before \<and> hope before \<and> \<not> charity before" "charity after"
    "\<And>s. charity s \<Longrightarrow> faith s \<and> hope s"
    "\<And>s. charity s \<Longrightarrow> faith s \<and> hope s \<Longrightarrow> formedFaith s \<and> formedHope s"
    "\<And>s. formedFaith s \<Longrightarrow> charity s" "\<And>s. formedHope s \<Longrightarrow> charity s"
  shows "(faith before \<and> hope before \<and> \<not> formedFaith before \<and> \<not> formedHope before) \<and>
    (faith after \<and> hope after \<and> formedFaith after \<and> formedHope after)"
  using assms by blast

lemma christs_charity_is_consistent_with_vision_and_possession_in_place_of_faith_and_hope:
  assumes sight: "clear christ" and awaits: "expects christ resurrection"
    and enjoys: "possesses christ beatitude" and future: "\<not> possesses christ resurrection"
    and unseen: "\<forall>x. faith x \<longrightarrow> \<not> clear x" and unpossessed: "\<forall>x. hope x \<longrightarrow> \<not> possesses x beatitude"
    and love: "charity christ"
  shows "(charity christ \<and> clear christ \<and> possesses christ beatitude) \<and>
    (\<not> faith christ \<and> \<not> hope christ) \<and> \<not> (\<forall>x. charity x \<longrightarrow> faith x \<and> hope x)"
proof -
  note result = present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds
    [where christ=christ and fruition=beatitude and resurrection=resurrection and possesses=possesses
      and expects=expects and seesClearly=clear and faithVirtue=faith and hopeVirtue=hope,
      OF sight awaits enjoys future unseen unpossessed]
  from result love sight enjoys show ?thesis by blast
qed

end
