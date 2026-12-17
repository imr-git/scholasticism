theory Moral_Measured_Passion
  imports Moral_Passions
begin

lemma passions_evaluated_through_voluntariness:
  fixes commanded permitted voluntary morallyAssessable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "commanded a \<or> permitted a"
    "\<forall> x. commanded x \<longrightarrow> voluntary x"
    "\<forall> x. permitted x \<longrightarrow> voluntary x"
    "\<forall> x. voluntary x \<longrightarrow> morallyAssessable x"
  shows "morallyAssessable a"
  using assms by blast

lemma two_senses_of_passion:
  fixes sensitive regulated peripatetic stoic :: "'a \<Rightarrow> bool"
    and p :: "'a"
  assumes "sensitive p"
    "regulated p"
    "\<forall> x. sensitive x \<longrightarrow> peripatetic x"
    "\<forall> x. stoic x \<longrightarrow> \<not> regulated x"
  shows "peripatetic p \<and> \<not> stoic p"
  using assms by blast

lemma regulated_affection_extends_rational_good:
  fixes governed :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and will appetite :: "'f"
    and p :: "'p"
  assumes "will \<noteq> appetite"
    "governed p will"
    "governed p appetite"
  shows "\<exists> x y. x \<noteq> y \<and> governed p x \<and> governed p y"
  using assms by blast

lemma envy_has_a_disordered_formal_object:
  fixes envies sadAt moralDefect :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and othersGood :: "'g \<Rightarrow> bool"
    and a :: "'a"
    and g :: "'g"
  assumes "envies a g"
    "\<forall> x y. envies x y \<longrightarrow> sadAt x y \<and> othersGood y"
    "\<forall> x y. sadAt x y \<longrightarrow> othersGood y \<longrightarrow> moralDefect x y"
  shows "moralDefect a g"
  using assms by blast

end
