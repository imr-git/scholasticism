theory Superstition_And_Measure
  imports Praise_And_Song
begin

lemma excess_of_worship_can_lie_in_its_addressee_without_excess_in_amount:
  fixes addressesUndueRecipient exceedsDueCircumstance excessiveAmount :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "addressesUndueRecipient act"
    "\<forall> a. addressesUndueRecipient a \<longrightarrow> exceedsDueCircumstance a"
    "\<not> excessiveAmount act"
  shows "\<not> (\<forall> a. exceedsDueCircumstance a \<longrightarrow> excessiveAmount a)"
  using assms by blast

lemma an_undue_manner_and_an_undue_recipient_differ_in_formal_object:
  fixes addressee :: "'a \<Rightarrow> 'p"
    and undueManner creatureWorship :: "'a"
    and god creature :: "'p"
  assumes "addressee undueManner = god"
    "addressee creatureWorship = creature"
    "god \<noteq> creature"
  shows "undueManner \<noteq> creatureWorship"
  using assms by metis

end
