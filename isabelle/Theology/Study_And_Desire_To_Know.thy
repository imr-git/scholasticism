theory Study_And_Desire_To_Know
  imports Temptation_And_Providence
begin

lemma practical_study_immediately_seeks_the_knowledge_that_guides_an_act:
  fixes studiesFor :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
    and directs :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
    and inquiry :: "'k"
    and work :: "'a"
  assumes "studiesFor inquiry work"
    "\<forall> k a. studiesFor k a \<longrightarrow> directs k a"
  shows "\<exists> k. studiesFor k work \<and> directs k work"
  using assms by blast

lemma studiousness_shares_temperances_mode_of_governing_an_appetite:
  fixes measuresDesireForKnowledge measuresNaturalAppetite alliedToTemperance :: "'v \<Rightarrow> bool"
    and studiousness :: "'v"
  assumes "measuresDesireForKnowledge studiousness"
    "\<forall> v. measuresDesireForKnowledge v \<longrightarrow> measuresNaturalAppetite v"
    "\<forall> v. measuresNaturalAppetite v \<longrightarrow> alliedToTemperance v"
  shows "alliedToTemperance studiousness"
  using assms by blast

end
