theory Health_Wisdom_And_The_Memory_Of_Pleasure
  imports Body_And_Pleasure
begin

lemma the_comparisons_in_sirach_and_wisdom_exclude_health_as_the_greatest_good:
  fixes preferred :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and wealth :: "'a \<Rightarrow> bool"
  assumes sirach: "preferred health gold" and wisdom_text: "preferred wisdom health"
    and trans: "\<And>x y z. preferred x y \<Longrightarrow> preferred y z \<Longrightarrow> preferred x z"
    and within: "\<And>g. wealth g \<Longrightarrow> preferred health g" and strict: "\<And>x. \<not> preferred x x"
  shows "preferred wisdom gold \<and> (\<forall>g. wealth g \<longrightarrow> preferred health g) \<and>
    \<not> wealth wisdom \<and> \<not> (\<forall>g. \<not> preferred g health)"
proof -
  have prior: "preferred wisdom gold \<and> \<not> (\<forall>g. \<not> preferred g health)"
    by (rule health_can_outrank_wealth_and_still_have_a_superior_good[OF sirach wisdom_text trans])
  have outside: "\<not> wealth wisdom" using trans[OF wisdom_text] within strict by blast
  show ?thesis using prior outside within by blast
qed

lemma a_remembered_pleasure_can_end_in_regret_without_regret_during_its_enjoyment:
  fixes enjoyment outcome :: nat
  assumes later: "enjoyment < outcome"
  shows "\<exists>enjoys regrets remembers :: nat \<Rightarrow> bool.
    enjoys enjoyment \<and> remembers outcome \<and> regrets outcome \<and>
    (\<forall>t. remembers t \<longrightarrow> (\<exists>s. s < t \<and> enjoys s)) \<and>
    \<not> (\<exists>t. enjoys t \<and> regrets t)"
  apply (rule exI[where x="\<lambda>t. t = enjoyment"])
  apply (rule exI[where x="\<lambda>t. t = outcome"])
  apply (rule exI[where x="\<lambda>t. t = outcome"])
  using later by auto

end
