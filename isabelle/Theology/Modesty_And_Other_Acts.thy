theory Modesty_And_Other_Acts
  imports Cruelty_And_Clemency
begin

lemma lesser_matters_of_moderation_still_require_a_virtue:
  fixes needsModeration temperancesStrictMatter fallsUnderModesty :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "needsModeration conduct"
    "\<not> temperancesStrictMatter conduct"
    "\<forall> a. needsModeration a \<longrightarrow> (\<not> temperancesStrictMatter a) \<longrightarrow> fallsUnderModesty a"
  shows "fallsUnderModesty conduct"
  using assms by blast

lemma modesty_in_ciceros_broad_sense_can_extend_to_inner_as_well_as_exterior_actions:
  fixes internal externalAct broadModesty :: "'a \<Rightarrow> bool"
    and hope gesture :: "'a"
  assumes "internal hope \<and> broadModesty hope"
    "externalAct gesture \<and> broadModesty gesture"
  shows "(\<exists> a. internal a \<and> broadModesty a) \<and> (\<exists> a. externalAct a \<and> broadModesty a)"
  using assms by blast

end
