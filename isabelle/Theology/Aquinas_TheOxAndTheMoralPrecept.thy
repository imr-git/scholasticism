theory Aquinas_TheOxAndTheMoralPrecept
  imports Aquinas_CertaintyOfProvisionAndModesOfOccurrence
begin

lemma the_masters_distinction_of_governance_from_moral_legislation_limits_imputation_to_moral_agents:
  fixes ox :: "'kind"
    and creature governed lawReceiver rational imputable :: "'kind \<Rightarrow> bool"
  assumes "creature ox"
    "\<forall> x. creature x \<longrightarrow> governed x"
    "\<not> rational ox"
    "\<forall> x. lawReceiver x \<longrightarrow> rational x"
    "\<forall> x. imputable x \<longrightarrow> lawReceiver x"
  shows "governed ox \<and> \<not> imputable ox \<and> \<not> (\<forall> x. governed x \<longrightarrow> lawReceiver x)"
  using universal_care_can_include_oxen_without_giving_them_the_rational_law[where ox=ox and creature=creature and governed=governed and lawReceiver=lawReceiver and rational=rational, OF assms(1-4)] assms(5) by blast

end
