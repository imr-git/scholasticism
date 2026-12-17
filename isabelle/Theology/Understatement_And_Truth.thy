theory Understatement_And_Truth
  imports Boasting_And_Excess
begin

lemma truthful_reticence_is_compatible_with_undisclosed_excellence:
  fixes possessed disclosed :: "'g \<Rightarrow> bool"
    and lesser greater :: "'g"
  assumes "possessed lesser \<and> disclosed lesser"
    "possessed greater \<and> \<not> disclosed greater"
    "\<forall> g. disclosed g \<longrightarrow> possessed g"
  shows "(\<forall> g. disclosed g \<longrightarrow> possessed g) \<and> (\<exists> g. disclosed g) \<and> (\<exists> g. possessed g \<and> \<not> disclosed g)"
  using assms by (rule modest_disclosure_can_be_true_without_disclosing_every_excellence)

lemma a_deceptive_motive_can_reverse_the_ordinary_comparison_with_boasting:
  fixes understates boasts :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and deception vanity :: "'a"
  assumes "understates deception"
    "boasts vanity"
    "graver deception vanity"
    "\<forall> a c. graver a c \<longrightarrow> \<not> graver c a"
  shows "\<not> (\<forall> a c. understates a \<longrightarrow> boasts c \<longrightarrow> graver c a)"
  using assms by blast

end
