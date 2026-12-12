theory Moral_Exterior
  imports Moral_Good_Will
begin

lemma apprehended_deed_and_executed_deed:
  fixes prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and judged chosen executed :: "'a"
  assumes "prior judged chosen"
    "prior chosen executed"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior judged chosen \<and> prior chosen executed \<and> judged \<noteq> executed"
  using assms by metis

lemma a_good_end_does_not_repair_defective_matter:
  fixes dueMatter intendsGood whollyGood :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "intendsGood a"
    "\<not> dueMatter a"
    "\<forall> x. whollyGood x \<longrightarrow> dueMatter x \<and> intendsGood x"
  shows "intendsGood a \<and> \<not> whollyGood a"
  using assms by blast

lemma independent_goodness_beside_the_end:
  fixes goodUnder :: "'g \<Rightarrow> 'r \<Rightarrow> bool"
    and pleasant curative :: "'r"
    and medicine :: "'g"
  assumes "goodUnder medicine pleasant"
    "goodUnder medicine curative"
    "pleasant \<noteq> curative"
  shows "\<exists> x y. x \<noteq> y \<and> goodUnder medicine x \<and> goodUnder medicine y"
  using assms by blast

lemma involuntary_failure_to_execute:
  fixes ready prevented involuntaryLoss costsMerit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "ready a"
    "prevented a"
    "\<forall> x. ready x \<longrightarrow> prevented x \<longrightarrow> involuntaryLoss x"
    "\<forall> x. involuntaryLoss x \<longrightarrow> \<not> costsMerit x"
  shows "\<not> costsMerit a"
  using assms by blast

lemma foreseen_regular_and_accidental_outcomes:
  fixes affects foreseen regular accidental :: "'e \<Rightarrow> bool"
    and e :: "'e"
  assumes "\<forall> x. affects x \<longrightarrow> foreseen x \<or> regular x"
    "\<forall> x. accidental x \<longrightarrow> \<not> regular x"
    "\<not> foreseen e"
    "accidental e"
  shows "\<not> affects e"
  using assms by blast

lemma natural_and_moral_unity:
  fixes physical :: "'phase \<Rightarrow> 'motion"
    and kind :: "'phase \<Rightarrow> 'moral"
    and early late :: "'phase"
    and walk :: "'motion"
    and good bad :: "'moral"
  assumes "physical early = walk \<and> physical late = walk"
    "kind early = good \<and> kind late = bad"
    "good \<noteq> bad"
  shows "physical early = physical late \<and> kind early \<noteq> kind late"
  using assms by metis

end
