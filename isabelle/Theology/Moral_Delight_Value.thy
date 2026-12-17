theory Moral_Delight_Value
  imports Moral_Delight_Effects
begin

lemma good_delight_in_a_virtuous_operation:
  fixes restsIn :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and conforms :: "'g \<Rightarrow> bool"
    and morallyGood :: "'a \<Rightarrow> bool"
    and a :: "'a"
    and virtue :: "'g"
  assumes "restsIn a virtue"
    "conforms virtue"
    "\<forall> x g. restsIn x g \<longrightarrow> conforms g \<longrightarrow> morallyGood x"
  shows "\<exists> x. morallyGood x"
  using assms by blast

lemma apparent_good_does_not_ensure_unqualified_goodness:
  fixes restsIn :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and seemsFitting fitting :: "'g \<Rightarrow> bool"
    and whollyGood :: "'a \<Rightarrow> bool"
    and a :: "'a"
    and g :: "'g"
  assumes "seemsFitting g"
    "\<not> fitting g"
    "restsIn a g"
    "\<forall> x y. whollyGood x \<longrightarrow> restsIn x y \<longrightarrow> fitting y"
  shows "seemsFitting g \<and> \<not> whollyGood a"
  using assms by blast

lemma delight_in_attained_knowledge_is_no_generation:
  fixes contemplating alreadyKnown delight learning :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "contemplating a"
    "alreadyKnown a"
    "\<forall> x. contemplating x \<longrightarrow> delight x"
    "\<forall> x. learning x \<longrightarrow> \<not> alreadyKnown x"
  shows "\<not> (\<forall> x. delight x \<longrightarrow> learning x)"
  using assms by blast

lemma sensible_pleasure_does_not_discriminate_virtue:
  fixes enjoysFood virtuous :: "'p \<Rightarrow> bool"
    and good bad :: "'p"
  assumes "enjoysFood good \<and> enjoysFood bad"
    "virtuous good \<and> \<not> virtuous bad"
  shows "enjoysFood good \<and> virtuous good \<and> \<not> (\<forall> x. enjoysFood x \<longrightarrow> virtuous x)"
  using assms by blast

end
