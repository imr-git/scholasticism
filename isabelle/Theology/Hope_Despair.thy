theory Hope_Despair
  imports Hope_And_Fear
begin

lemma the_promised_possibility_of_pardon_conflicts_with_universal_despair:
  fixes turns pardonPossible :: "'a \<Rightarrow> bool"
    and penitent :: "'a"
  assumes "turns penitent"
    "\<forall> x. turns x \<longrightarrow> pardonPossible x"
  shows "\<not> (\<forall> x. turns x \<longrightarrow> \<not> pardonPossible x)"
  using assms by blast

lemma a_universal_profession_can_survive_a_mistaken_personal_estimate:
  fixes professesRemission hopesForOwnRemission :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "professesRemission person"
    "\<not> hopesForOwnRemission person"
  shows "\<not> (\<forall> x. professesRemission x \<longrightarrow> hopesForOwnRemission x)"
  using assms by blast

lemma despair_can_remove_a_motive_to_persist_in_good_work:
  fixes continues reliesOnHope despairs :: "'a \<Rightarrow> bool"
    and worker :: "'a"
  assumes "despairs worker"
    "\<forall> x. despairs x \<longrightarrow> \<not> reliesOnHope x"
    "continues worker \<longrightarrow> reliesOnHope worker"
  shows "\<not> continues worker"
  using assms by blast

lemma dejection_can_remove_a_condition_from_the_object_of_hope:
  assumes "discouraged" "discouraged \<longrightarrow> \<not> prospect_possible p g"
  shows "\<not> hope_object p g"
proof (rule an_apprehended_impossibility_excludes_the_act_of_hope)
  show "\<not> prospect_possible p g" using assms by blast
qed

end
