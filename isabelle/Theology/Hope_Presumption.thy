theory Hope_Presumption
  imports Hope_Despair
begin

lemma relying_on_aid_does_not_entail_warrant_for_any_requested_outcome:
  fixes claimed promisedUnderConditions :: "'g \<Rightarrow> bool"
    and pardonWithoutRepentance :: "'g"
  assumes "claimed pardonWithoutRepentance"
    "\<not> promisedUnderConditions pardonWithoutRepentance"
  shows "\<not> (\<forall> g. claimed g \<longrightarrow> promisedUnderConditions g)"
  using assms by blast

lemma pardon_with_repentance_does_not_warrant_pardon_without_it:
  fixes receivesPardon repents expectsPardon :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "expectsPardon person"
    "\<not> repents person"
    "\<forall> x. receivesPardon x \<longrightarrow> repents x"
  shows "expectsPardon person \<and> \<not> receivesPardon person"
  using assms by blast

lemma hope_and_presumption_can_share_an_object_while_differing_in_order:
  fixes restsOn :: "'v \<Rightarrow> 'g"
    and ordered :: "'v \<Rightarrow> bool"
    and hope presumption :: "'v"
  assumes "restsOn hope = restsOn presumption"
    "ordered hope"
    "\<not> ordered presumption"
  shows "restsOn hope = restsOn presumption \<and> hope \<noteq> presumption"
  using assms by metis

lemma overestimating_ones_own_power_differs_from_claiming_exceptional_treatment:
  fixes motive :: "'m \<Rightarrow> 'g"
    and display privilege :: "'g"
    and selfReliance exceptionalClaim :: "'m"
  assumes "motive selfReliance = display"
    "motive exceptionalClaim = privilege"
    "display \<noteq> privilege"
  shows "selfReliance \<noteq> exceptionalClaim"
  using assms by metis

end
