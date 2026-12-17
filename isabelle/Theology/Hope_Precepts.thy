theory Hope_Precepts
  imports Hope_Presumption
begin

lemma a_promise_can_introduce_hope_before_a_command_is_received:
  fixes hearsPromise hopes disposedToObey :: "'a \<Rightarrow> bool"
    and hearer :: "'a"
  assumes "hearsPromise hearer"
    "\<forall> x. hearsPromise x \<longrightarrow> hopes x"
    "\<forall> x. hopes x \<longrightarrow> disposedToObey x"
  shows "disposedToObey hearer"
  using assms by blast

lemma reverence_and_fear_of_penalty_have_distinct_roles_in_a_law:
  fixes inducesObservance directsReverence :: "'l \<Rightarrow> bool"
    and threat precept :: "'l"
  assumes "inducesObservance threat"
    "directsReverence precept"
    "\<not> directsReverence threat"
  shows "threat \<noteq> precept \<and> inducesObservance threat"
  using assms by metis

end
