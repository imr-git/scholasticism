theory Justice_And_The_Accused
  imports Justice_And_Accusation
begin

lemma the_historical_duty_to_answer_is_limited_by_the_questioners_office:
  fixes withinJurisdiction answerRequired :: "'q \<Rightarrow> bool"
    and query :: "'q"
  assumes "\<not> withinJurisdiction query"
    "\<forall> q. answerRequired q \<longrightarrow> withinJurisdiction q"
  shows "\<not> answerRequired query"
  using assms by blast

lemma silence_about_a_fact_and_asserting_its_negation_are_distinct:
  fixes omitsStatement assertsFalsehood :: "'a \<Rightarrow> bool"
    and silence :: "'a"
  assumes "omitsStatement silence"
    "\<not> assertsFalsehood silence"
  shows "\<not> (\<forall> a. omitsStatement a \<longrightarrow> assertsFalsehood a)"
  using assms by blast

lemma an_appeal_for_redress_and_an_appeal_for_delay_have_different_ends:
  fixes purpose :: "'a \<Rightarrow> 'e"
    and appealForRedress appealForObstruction :: "'a"
    and redress delay :: "'e"
  assumes "purpose appealForRedress = redress"
    "purpose appealForObstruction = delay"
    "redress \<noteq> delay"
  shows "appealForRedress \<noteq> appealForObstruction"
  using assms by metis

lemma the_pronouncement_of_a_sentence_does_not_alone_establish_its_justice:
  fixes pronounced just :: "'s \<Rightarrow> bool"
    and unjustSentence :: "'s"
  assumes "pronounced unjustSentence"
    "\<not> just unjustSentence"
  shows "\<not> (\<forall> s. pronounced s \<longrightarrow> just s)"
  using assms by blast

end
