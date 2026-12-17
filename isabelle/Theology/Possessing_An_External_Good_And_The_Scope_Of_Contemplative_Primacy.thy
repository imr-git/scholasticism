theory Possessing_An_External_Good_And_The_Scope_Of_Contemplative_Primacy
  imports Contemplation_And_Its_Limits
begin

lemma possessing_an_external_good_can_leave_the_operation_of_possession_distinct_from_its_object:
  assumes possession: "hasInAct practical product" and external: "\<not> isInternal practical product"
    and vision: "hasInAct contemplation truth" and immanent: "isInternal contemplation truth"
  shows "(\<exists>a g. hasInAct a g \<and> \<not> isInternal a g) \<and> (\<exists>a g. hasInAct a g \<and> isInternal a g) \<and>
    \<not> (\<forall>a g. hasInAct a g \<longrightarrow> isInternal a g)"
  using assms by blast

lemma primacy_by_itself_leaves_open_whether_another_activity_also_contributes:
  shows "\<exists>(primary :: bool \<Rightarrow> bool \<Rightarrow> bool) (contributing :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>s a. primary s a \<longleftrightarrow> a = True) \<and> (\<forall>s. contributing s True) \<and>
    contributing True False \<and> \<not> contributing False False"
  by (rule exI[where x="\<lambda>_ a. a"], rule exI[where x="\<lambda>s a. a \<or> s"], simp)

end
