theory Presumption_And_Capacity
  imports Magnanimity_And_Honor
begin

lemma an_undertaking_outside_ones_power_fails_the_measure_of_capacity:
  fixes exceedsCapacity fitsCapacity prudentUndertaking :: "'a \<Rightarrow> bool"
    and project :: "'a"
  assumes "exceedsCapacity project"
    "\<forall> a. exceedsCapacity a \<longrightarrow> \<not> fitsCapacity a"
    "\<forall> a. prudentUndertaking a \<longrightarrow> fitsCapacity a"
  shows "\<not> prudentUndertaking project"
  using assms by blast

lemma a_smaller_undertaking_can_be_the_presumptuous_one:
  "\<exists>small large weak strong :: nat. small < large \<and> weak < small \<and> large \<le> strong"
  by (intro exI[where x=2] exI[where x=5] exI[where x=1] exI[where x=5]) simp

end
