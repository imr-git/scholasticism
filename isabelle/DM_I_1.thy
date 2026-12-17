theory DM_I_1
  imports Main
begin

text \<open>The six opinions examined in DM I.1 and the answer in paragraph 26.\<close>
datatype proposal =
    Including_Beings_Of_Reason | Including_Mere_Aggregates | God_Alone
  | Immaterial_Substance | Categorized_Being | Substance | Real_Being

definition adequate :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
  "adequate direct proposed \<longleftrightarrow> (\<forall>x. proposed x \<longleftrightarrow> direct x)"

text \<open>Each topic is taken under a description. A mere aggregate is
  considered precisely as such (I.1, paragraph 5).\<close>
locale subject_matter =
  fixes direct real_being being_of_reason mere_aggregate substance immaterial
      in_category :: "'a \<Rightarrow> bool"
    and god :: 'a
begin

abbreviation in_subject_matter where "in_subject_matter \<equiv> direct"
abbreviation thought_construct where "thought_construct \<equiv> being_of_reason"

fun covers :: "proposal \<Rightarrow> 'a \<Rightarrow> bool" where
  "covers Including_Beings_Of_Reason x = ((real_being x \<or> mere_aggregate x) \<or> thought_construct x)"
| "covers Including_Mere_Aggregates x = (real_being x \<or> mere_aggregate x)"
| "covers God_Alone x = (x = god)"
| "covers Immaterial_Substance x = (substance x \<and> immaterial x)"
| "covers Categorized_Being x = in_category x"
| "covers Substance x = substance x"
| "covers Real_Being x = real_being x"

end

locale scope_tests = subject_matter +
  assumes god_direct: "direct god"
    and god_substance: "substance god"
    and god_outside_categories: "\<not> in_category god"
    and real_accident: "\<exists>x. direct x \<and> \<not> substance x"
    and aggregate_witness: "\<exists>x. mere_aggregate x \<and> \<not> direct x"
begin

theorem only_real_being:
  assumes fit: "adequate in_subject_matter (covers p)"
  shows "p = Real_Being"
proof (cases p)
  case Including_Beings_Of_Reason
  with fit aggregate_witness show ?thesis by (auto simp: adequate_def)
next
  case Including_Mere_Aggregates
  with fit aggregate_witness show ?thesis by (auto simp: adequate_def)
next
  case God_Alone
  with fit real_accident god_substance show ?thesis by (auto simp: adequate_def)
next
  case Immaterial_Substance
  with fit real_accident show ?thesis by (auto simp: adequate_def)
next
  case Categorized_Being
  with fit god_direct god_outside_categories show ?thesis by (auto simp: adequate_def)
next
  case Substance
  with fit real_accident show ?thesis by (auto simp: adequate_def)
next
  case Real_Being
  then show ?thesis .
qed

text \<open>I.1, paragraph 26, conditional on the catalogue containing an adequate proposal.\<close>
theorem real_being_adequate_of_tests:
  assumes "\<exists>p. adequate in_subject_matter (covers p)"
  shows "adequate in_subject_matter real_being"
proof -
  from assms obtain p where fit: "adequate in_subject_matter (covers p)" by blast
  from only_real_being[OF fit] fit show ?thesis by (simp add: adequate_def)
qed

lemmas real_being_adequate = real_being_adequate_of_tests

end
locale scope_evidence = subject_matter +
  assumes god_direct: "direct god"
    and god_substance: "substance god"
    and god_outside_categories: "\<not> in_category god"
    and real_accident: "\<exists>x. direct x \<and> \<not> substance x"
    and reason_witness: "\<exists>x. being_of_reason x \<and> \<not> direct x"
    and aggregate_witness: "\<exists>x. mere_aggregate x \<and> \<not> direct x"
begin

sublocale tests: scope_tests
  by unfold_locales (use god_direct god_substance god_outside_categories real_accident aggregate_witness in blast)+

lemmas only_real_being = tests.only_real_being
theorem real_being_adequate:
  assumes "\<exists>p. adequate in_subject_matter (covers p)"
  shows "adequate in_subject_matter real_being"
  using tests.real_being_adequate_of_tests[OF assms] .

end
end
