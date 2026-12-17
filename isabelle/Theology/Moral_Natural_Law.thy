theory Moral_Natural_Law
  imports Moral_Eternal_Law
begin

lemma a_precept_held_habitually_differs_from_the_habit:
  fixes retainedBy :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and precept habit :: "'d"
  assumes "retainedBy precept habit"
    "\<forall> x. \<not> retainedBy x x"
  shows "precept \<noteq> habit"
  using assms by metis

lemma natural_inclinations_specify_the_first_practical_precept:
  fixes naturallyInclined apprehendedGood toBePursued :: "'g \<Rightarrow> bool"
    and life :: "'g"
  assumes "naturallyInclined life"
    "\<forall> g. naturallyInclined g \<longrightarrow> apprehendedGood g"
    "\<forall> g. apprehendedGood g \<longrightarrow> toBePursued g"
  shows "toBePursued life"
  using assms by blast

lemma virtuous_action_as_such_differs_from_its_discovered_specification:
  fixes rational underGeneralPrecept immediatelyDetermined :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "rational practice"
    "\<forall> x. rational x \<longrightarrow> underGeneralPrecept x"
    "\<not> immediatelyDetermined practice"
  shows "underGeneralPrecept practice \<and> \<not> immediatelyDetermined practice"
  using assms by blast

lemma exception_to_returning_a_deposit_leaves_the_common_principle:
  fixes deposit harmfulReturn dueReturn :: "'a \<Rightarrow> bool"
    and dangerousCase :: "'a"
  assumes "deposit dangerousCase"
    "harmfulReturn dangerousCase"
    "\<forall> x. harmfulReturn x \<longrightarrow> \<not> dueReturn x"
  shows "\<not> (\<forall> x. deposit x \<longrightarrow> dueReturn x)"
  using assms by blast

lemma addition_of_a_determination_need_not_remove_a_first_precept:
  fixes original added :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "original a"
    "\<exists> x. added x \<and> \<not> original x"
  shows "(original a \<or> added a) \<and> \<not> (\<forall> x. original x \<or> added x \<longrightarrow> original x)"
  using assms by blast

lemma failure_in_particular_application_does_not_erase_a_first_principle:
  fixes knowsUniversal passionInterferes appliesHere :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "knowsUniversal a"
    "passionInterferes a"
    "\<forall> x. passionInterferes x \<longrightarrow> \<not> appliesHere x"
  shows "\<not> (\<forall> x. knowsUniversal x \<longrightarrow> appliesHere x)"
  using assms by (rule knowledge_in_habit_does_not_entail_particular_application)

end
