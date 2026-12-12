theory Moral_Habit_Growth
  imports Moral_Habit_Causes
begin

record 'claim mastery =
  knows :: "'claim \<Rightarrow> bool"
  readiness :: nat

lemma same_extension_different_readiness:
  fixes content :: "'claim \<Rightarrow> bool" and n :: nat
  shows "\<exists>(x::'claim mastery) (y::'claim mastery). knows x = content \<and> knows y = content \<and> readiness x = n \<and> readiness x < readiness y"
proof -
  let ?x = "\<lparr>knows = content, readiness = n\<rparr>"
  let ?y = "\<lparr>knows = content, readiness = Suc n\<rparr>"
  have witness: "knows ?x = content \<and> knows ?y = content \<and> readiness ?x = n \<and> readiness ?x < readiness ?y" by simp
  show ?thesis
    apply (rule exI[where x="?x"])
    apply (rule exI[where x="?y"])
    apply (rule witness)
    done
qed

lemma enlargement_by_new_conclusion:
  fixes initial :: "'claim mastery"
  assumes "\<not> knows initial new_claim"
  shows "\<exists>next :: 'claim mastery.
    (\<forall>p. knows initial p \<longrightarrow> knows next p) \<and> knows next new_claim \<and>
    \<not> knows initial new_claim \<and> readiness initial = readiness next"
proof -
  let ?next = "initial\<lparr>knows := \<lambda>p. knows initial p \<or> p = new_claim\<rparr>"
  show ?thesis using assms by (intro exI[of _ ?next]) auto
qed

lemma exercise_can_fall_short_of_the_habit:
  fixes sameKind deficient preparesGrowth :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sameKind a"
    "deficient a"
    "\<forall> x. deficient x \<longrightarrow> \<not> preparesGrowth x"
  shows "\<not> (\<forall> x. sameKind x \<longrightarrow> preparesGrowth x)"
  using assms by blast

end
