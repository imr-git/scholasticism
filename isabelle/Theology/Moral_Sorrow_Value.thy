theory Moral_Sorrow_Value
  imports Moral_Sorrow_Remedies
begin

lemma sorrow_fitting_given_an_evil:
  fixes recognizes rejects sorrows :: "'e \<Rightarrow> bool"
    and e :: "'e"
  assumes "recognizes e"
    "rejects e"
    "\<forall> x. \<not> sorrows x \<longrightarrow> \<not> recognizes x \<or> \<not> rejects x"
  shows "sorrows e"
  using assms by blast

lemma right_judgment_and_will_make_sorrow_honorable:
  fixes rightJudgment rightRefusal honorable :: "'a \<Rightarrow> bool"
    and sorrow :: "'a"
  assumes "rightJudgment sorrow"
    "rightRefusal sorrow"
    "\<forall> x. rightJudgment x \<longrightarrow> rightRefusal x \<longrightarrow> honorable x"
  shows "\<exists> x. rightJudgment x \<and> rightRefusal x \<and> honorable x"
  using assms by blast

lemma sorrow_works_toward_repentance:
  fixes grievesAtSin rejectsSin directedToRepentance :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "grievesAtSin p"
    "\<forall> x. grievesAtSin x \<longrightarrow> rejectsSin x"
    "\<forall> x. rejectsSin x \<longrightarrow> directedToRepentance x"
  shows "directedToRepentance p"
  using assms by blast

lemma sorrow_is_not_the_worst_evil:
  fixes realEvil apparentEvil :: "'a \<Rightarrow> bool"
    and worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "realEvil a \<or> apparentEvil a"
    "\<forall> x. realEvil x \<longrightarrow> (\<exists> y. worse y x)"
    "\<forall> x. apparentEvil x \<longrightarrow> (\<exists> y. worse y x)"
  shows "\<not> (\<forall> y. \<not> worse y a)"
  using assms by blast

end
