theory Dress_And_Intention
  imports Play_And_Outward_Conduct
begin

lemma plain_appearance_alone_does_not_exclude_vainglory:
  fixes plainAppearance seeksRecognition freeOfVainglory :: "'a \<Rightarrow> bool"
    and display :: "'a"
  assumes "plainAppearance display"
    "seeksRecognition display"
    "\<forall> a. seeksRecognition a \<longrightarrow> \<not> freeOfVainglory a"
  shows "\<not> (\<forall> a. plainAppearance a \<longrightarrow> freeOfVainglory a)"
  using assms by blast

lemma desire_to_please_a_spouse_and_an_intention_to_deceive_differ:
  fixes outwardAdornment fittingMaritalEnd deceptiveEnd :: "'a \<Rightarrow> bool"
    and clothing :: "'a"
  assumes "outwardAdornment clothing"
    "fittingMaritalEnd clothing"
    "\<not> deceptiveEnd clothing"
  shows "\<exists> a. outwardAdornment a \<and> fittingMaritalEnd a \<and> \<not> deceptiveEnd a"
  using assms by blast

end
