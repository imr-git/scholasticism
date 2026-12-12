theory Faintheartedness_And_Capacity
  imports Vainglory_And_Manifestation
begin

lemma refusing_a_fitting_work_can_fall_short_of_ones_capacity:
  fixes suitedToCapacity fearfullyAbandoned realizesDueWork :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "suitedToCapacity task"
    "fearfullyAbandoned task"
    "\<forall> a. fearfullyAbandoned a \<longrightarrow> \<not> realizesDueWork a"
  shows "\<exists> a. suitedToCapacity a \<and> \<not> realizesDueWork a"
  using assms by blast

lemma withdrawal_from_a_deserved_great_act_opposes_magnanimity_by_object:
  fixes withdrawsFromDueGreatWork willingForDueGreatWork magnanimous :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "withdrawsFromDueGreatWork response"
    "\<forall> a. withdrawsFromDueGreatWork a \<longrightarrow> \<not> willingForDueGreatWork a"
    "\<forall> a. magnanimous a \<longrightarrow> willingForDueGreatWork a"
  shows "\<not> magnanimous response"
  using assms by blast

end
