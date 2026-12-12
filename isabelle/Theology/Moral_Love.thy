theory Moral_Love
  imports Moral_Passion_Order
begin

lemma sensitive_love_concupiscible:
  "passion_object Love = SimpleGood \<and> faculty_of Love = Concupiscible" by simp

lemma love_as_first_affection:
  fixes complacent desiresAbsent receivesChange undergoes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and g :: "'g"
  assumes "desiresAbsent person g"
    "\<forall> p x. desiresAbsent p x \<longrightarrow> complacent p x"
    "\<forall> p x. complacent p x \<longrightarrow> receivesChange p x"
    "\<forall> p x. receivesChange p x \<longrightarrow> undergoes p x"
  shows "complacent person g \<and> undergoes person g"
  using assms by blast

lemma dilection_requires_choice:
  fixes loves chooses dilection :: "'p \<Rightarrow> bool"
    and animal :: "'p"
  assumes "loves animal"
    "\<not> chooses animal"
    "\<forall> p. dilection p \<longrightarrow> chooses p"
  shows "loves animal \<and> \<not> dilection animal"
  using assms by blast

lemma willing_good_for_another_has_two_terms:
  fixes willsFor :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and asGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and asBeneficiary :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and lover friend :: "'p"
    and gift :: "'g"
  assumes "willsFor lover gift friend"
    "\<forall> p g q. willsFor p g q \<longrightarrow> asGood p g"
    "\<forall> p g q. willsFor p g q \<longrightarrow> asBeneficiary p q"
  shows "asGood lover gift \<and> asBeneficiary lover friend"
  using assms by blast

end
