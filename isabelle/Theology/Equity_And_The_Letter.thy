theory Equity_And_The_Letter
  imports Prodigality_And_Measure
begin

lemma a_return_of_property_can_follow_the_letter_yet_defeat_the_common_good:
  fixes followsOrdinaryRule gravelyHarmsCommunity equitable :: "'a \<Rightarrow> bool"
    and returnAct :: "'a"
  assumes "followsOrdinaryRule returnAct"
    "gravelyHarmsCommunity returnAct"
    "\<forall> a. gravelyHarmsCommunity a \<longrightarrow> \<not> equitable a"
  shows "\<not> (\<forall> a. followsOrdinaryRule a \<longrightarrow> equitable a)"
  using assms by blast

lemma equity_can_be_justice_and_govern_a_particular_application_of_the_letter:
  fixes equity servesDueRight isJustice directsLetter :: "'a \<Rightarrow> bool"
    and judgmentAct :: "'a"
  assumes "equity judgmentAct"
    "\<forall> a. equity a \<longrightarrow> servesDueRight a"
    "\<forall> a. servesDueRight a \<longrightarrow> isJustice a"
    "\<forall> a. equity a \<longrightarrow> directsLetter a"
  shows "isJustice judgmentAct \<and> directsLetter judgmentAct"
  using assms by blast

end
