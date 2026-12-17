theory Boasting_And_Excess
  imports Pretense_And_Hypocrisy
begin

lemma a_claim_above_reputation_can_still_be_accurate:
  "\<exists>reputation claim actual :: nat. reputation < claim \<and> claim = actual \<and> \<not> actual < claim"
  by (intro exI[where x=1] exI[where x=2]) simp

lemma the_object_or_desired_gain_can_make_a_boast_grave:
  fixes denigratesGod intendsGraveHarm contraryToCharity :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "denigratesGod boast \<or> intendsGraveHarm boast"
    "\<forall> a. denigratesGod a \<longrightarrow> contraryToCharity a"
    "\<forall> a. intendsGraveHarm a \<longrightarrow> contraryToCharity a"
  shows "contraryToCharity boast"
  using assms by blast

end
