theory Loss_Of_Original_Integrity
  imports First_Fault_And_Pride
begin

lemma loss_of_a_preternatural_gift_can_explain_the_loss_of_its_effect_under_an_explicit_dependency:
  fixes retainsIntegrity retainsOriginalProtection :: "'p \<Rightarrow> bool"
    and fallen :: "'p"
  assumes "\<not> retainsIntegrity fallen"
    "\<forall> p. retainsOriginalProtection p \<longrightarrow> retainsIntegrity p"
  shows "\<not> retainsOriginalProtection fallen"
  using assms by blast

lemma loss_of_a_state_can_remove_an_entitlement_annexed_to_it:
  fixes retainsInnocence retainsGardenPrivilege :: "'p \<Rightarrow> bool"
    and firstParents :: "'p"
  assumes "\<not> retainsInnocence firstParents"
    "\<forall> p. retainsGardenPrivilege p \<longrightarrow> retainsInnocence p"
  shows "\<not> retainsGardenPrivilege firstParents"
  using assms by blast

end
