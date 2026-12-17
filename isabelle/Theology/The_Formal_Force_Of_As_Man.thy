theory The_Formal_Force_Of_As_Man
  imports Concrete_Predication
begin

lemma predication_under_an_assumed_nature_does_not_require_identity_with_it:
  fixes has asTo :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "has christ humanity" "created humanity" "christ \<noteq> humanity"
    "\<forall>b n. has b n \<longrightarrow> created n \<longrightarrow> asTo b n"
  shows "(created humanity \<and> asTo christ humanity) \<and> \<not> (\<forall>b n. asTo b n \<longrightarrow> b = n)"
  using assms by blast

lemma a_formally_true_reduplication_can_fail_when_the_term_is_used_to_designate_the_bearer:
  assumes "createdNature human" "\<not> createdBearer son"
  shows "\<exists>reads. (reads According_To_Nature = createdNature human) \<and>
    (reads According_To_Person = createdBearer son) \<and> \<not> (reads According_To_Nature \<longrightarrow> reads According_To_Person)"
  using created_as_to_humanity_and_uncreated_as_to_person[where created_nature=createdNature and nature=human and created_subject=createdBearer and subj=son, OF assms] by blast

lemma the_rule_for_a_bearer_with_only_human_nature_has_a_two_nature_counterexample:
  fixes has :: "'b \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "has ordinary human" "\<forall>n. has ordinary n \<longrightarrow> n = human" "has son human" "has son divine"
    "created human" "\<not> created divine"
  shows "(has ordinary human \<and> (\<forall>n. has ordinary n \<longrightarrow> created n)) \<and> (has son human \<and> created human) \<and>
    \<not> (\<forall>n. has son n \<longrightarrow> created n)"
  using assms by blast

lemma exclusion_of_creator_at_the_human_respect_decides_only_that_respect:
  assumes "\<forall>r. creator r \<or> creature r" "\<not> creator human" "creator divine"
  shows "creature human \<and> \<not> (\<forall>r. \<not> creator r)"
  using assms by blast

end
