theory Worship_And_Mediation
  imports Priesthood_Of_Christ
begin

lemma many_reasons_for_honour_can_terminate_in_exactly_one_person:
  assumes "recipient created = christ" "recipient uncreated = christ" "created \<noteq> uncreated"
  shows "(\<forall>p. (p = recipient created \<or> p = recipient uncreated) = (p = christ)) \<and> created \<noteq> uncreated"
  using assms by simp

lemma worship_of_the_incarnate_word_can_be_specified_by_its_ground:
  assumes "latria christ deity" "dulia christ humanity" "\<not> latria christ humanity"
  shows "deity \<noteq> humanity \<and> latria christ deity \<and> dulia christ humanity" using assms by auto

lemma relative_honour_of_an_image_follows_its_prototype:
  assumes "represents icon = christ" "latria christ" "\<And>i. relative i = latria (represents i)" "\<not> intrinsic icon"
  shows "relative icon \<and> \<not> intrinsic icon" using assms by simp

lemma a_replica_can_share_representation_without_sharing_contact:
  assumes "depicts original" "touched original" "depicts replica" "\<not> touched replica"
    "\<And>x. depicts x \<or> touched x \<Longrightarrow> revered x"
  shows "(depicts original \<and> touched original) \<and> revered original \<and> revered replica \<and> original \<noteq> replica"
  using assms by blast

lemma preeminent_honour_for_mary_preserves_the_limit_of_latria:
  assumes "\<not> divine mary" "\<And>p. latria p \<Longrightarrow> divine p" "mother mary" "\<And>p. mother p \<Longrightarrow> hyperdulia p"
  shows "hyperdulia mary \<and> \<not> latria mary" using assms by blast

lemma honour_in_memory_of_a_saint_can_extend_to_the_body:
  assumes "esteemed saint" "relic body saint" "\<And>i p. relic i p \<Longrightarrow> remembers i p"
    "\<And>i p. esteemed p \<Longrightarrow> remembers i p \<Longrightarrow> honoured i" "raised body"
  shows "(remembers body saint \<and> honoured body) \<and> raised body" using assms by blast

lemma unique_perfect_mediation_admits_ministerial_cooperation:
  assumes "completes christ" "\<And>p. completes p \<Longrightarrow> p = christ" "assists minister"
    "\<And>p. completes p \<or> assists p \<Longrightarrow> mediator p" "minister \<noteq> christ"
  shows "mediator christ \<and> mediator minister \<and> \<not> completes minister" using assms by blast

lemma human_mediation_combines_distinct_respects_and_two_directions:
  assumes human: "nature christ = nature people" and distinction: "nature christ \<noteq> nature god"
    and dignity: "degree christ \<noteq> degree people" and gifts: "mediates christ god people"
    and requests: "mediates christ people god"
    and office: "\<And>p. mediates p god people \<Longrightarrow> mediates p people god \<Longrightarrow> priest p"
  shows "(nature christ = nature people \<and> christ \<noteq> god \<and> christ \<noteq> people) \<and>
    (priest christ \<and> (god,people) \<noteq> (people,god))"
proof -
  have endpoints: "god \<noteq> people" using human distinction by auto
  have office_result: "priest christ \<and> (god,people) \<noteq> (people,god)"
    by (rule the_two_directions_of_priestly_mediation[where christ=christ and god=god and people=people and mediates=mediates and priest=priest])
      (use gifts requests office endpoints in auto)
  with human distinction dignity show ?thesis by auto
qed

end
