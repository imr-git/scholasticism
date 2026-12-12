theory Justice_And_Witnesses
  imports Justice_And_The_Accused
begin

lemma witnessing_to_save_an_innocent_person_appeals_to_a_positive_duty:
  fixes needsTestimony :: "'c \<Rightarrow> bool"
    and hasEvidence oughtToAssist :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and witness :: "'p"
    and danger :: "'c"
  assumes "needsTestimony danger"
    "hasEvidence witness danger"
    "\<forall> p c. needsTestimony c \<longrightarrow> hasEvidence p c \<longrightarrow> oughtToAssist p c"
  shows "oughtToAssist witness danger"
  using assms by blast

lemma converging_testimony_can_supply_judicial_warrant_without_necessity:
  fixes warrantsOrdinaryJudgment infallible :: "'c \<Rightarrow> bool"
    and testimony :: "'c"
  assumes "warrantsOrdinaryJudgment testimony"
    "\<not> infallible testimony"
  shows "\<not> (\<forall> c. warrantsOrdinaryJudgment c \<longrightarrow> infallible c)"
  using assms by blast

lemma a_limit_on_testimonial_competence_need_not_allege_personal_guilt:
  fixes reliableInMatter guilty admittedOnGroundOfReliability :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "\<not> reliableInMatter witness"
    "\<not> guilty witness"
    "\<forall> p. admittedOnGroundOfReliability p \<longrightarrow> reliableInMatter p"
  shows "\<not> admittedOnGroundOfReliability witness \<and> \<not> guilty witness"
  using assms by blast

lemma false_sworn_testimony_can_join_perjury_with_an_injury_to_the_neighbor:
  fixes falselySworn deprivesOfDue perjury injustice :: "'a \<Rightarrow> bool"
    and deposition :: "'a"
  assumes "falselySworn deposition"
    "deprivesOfDue deposition"
    "\<forall> a. falselySworn a \<longrightarrow> perjury a"
    "\<forall> a. deprivesOfDue a \<longrightarrow> injustice a"
  shows "perjury deposition \<and> injustice deposition"
  using assms by blast

end
