theory Daring_And_Measure
  imports Fearlessness_And_Measure
begin

lemma a_measured_movement_of_daring_need_not_be_rashness:
  fixes daring measured rash :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "daring response"
    "measured response"
    "\<forall> a. rash a \<longrightarrow> \<not> measured a"
  shows "\<exists> a. daring a \<and> \<not> rash a"
  using assms by blast

lemma excessive_daring_opposes_the_measure_proper_to_fortitude:
  fixes excessiveDaring rightlyModeratesDaring conformsToFortitude :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "excessiveDaring act"
    "\<forall> a. excessiveDaring a \<longrightarrow> \<not> rightlyModeratesDaring a"
    "\<forall> a. conformsToFortitude a \<longrightarrow> rightlyModeratesDaring a"
  shows "\<not> conformsToFortitude act"
  using assms by blast

end
