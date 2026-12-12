theory Truth_And_Manifestation
  imports Redress_And_Intention
begin

lemma a_habit_of_truthful_speech_and_the_truth_of_a_sign_have_distinct_roles:
  fixes disposesToward :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and signifiesTruly :: "'a \<Rightarrow> bool"
    and habit :: "'h"
    and act :: "'a"
  assumes "disposesToward habit act"
    "signifiesTruly act"
  shows "\<exists> a. disposesToward habit a \<and> signifiesTruly a"
  using assms by blast

lemma the_order_of_sign_to_thing_specifies_a_particular_good:
  fixes signFitsThing wellOrderedManifestation goodAsManifestation :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "signFitsThing act"
    "\<forall> a. signFitsThing a \<longrightarrow> wellOrderedManifestation a"
    "\<forall> a. wellOrderedManifestation a \<longrightarrow> goodAsManifestation a"
  shows "goodAsManifestation act"
  using assms by blast

lemma a_debt_of_truth_can_be_moral_without_being_a_strict_legal_debt:
  fixes towardAnother morallyDue legallyDue :: "'a \<Rightarrow> bool"
    and disclosure :: "'a"
  assumes "towardAnother disclosure"
    "morallyDue disclosure"
    "\<not> legallyDue disclosure"
  shows "\<exists> a. towardAnother a \<and> morallyDue a \<and> \<not> legallyDue a"
  using assms by blast

lemma modest_disclosure_can_be_true_without_disclosing_every_excellence:
  fixes possessed disclosed :: "'g \<Rightarrow> bool"
    and lesser greater :: "'g"
  assumes "possessed lesser \<and> disclosed lesser"
    "possessed greater \<and> \<not> disclosed greater"
    "\<forall> g. disclosed g \<longrightarrow> possessed g"
  shows "(\<forall> g. disclosed g \<longrightarrow> possessed g) \<and> (\<exists> g. disclosed g) \<and> (\<exists> g. possessed g \<and> \<not> disclosed g)"
  using assms by blast

end
