theory Moral_Passivity
  imports Moral_Imputation
begin

lemma proper_passion_belongs_to_the_composite:
  fixes receives loses bodilyChange compositeAffected :: "'a \<Rightarrow> bool"
    and x :: "'a"
  assumes "receives x \<and> loses x"
    "\<forall> a. receives a \<longrightarrow> loses a \<longrightarrow> bodilyChange a"
    "\<forall> a. bodilyChange a \<longrightarrow> compositeAffected a"
  shows "bodilyChange x \<and> compositeAffected x"
  using assms by blast

lemma appetite_is_drawn_to_the_thing_itself:
  fixes approaches holdsLikeness :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and showsPassivity :: "'f \<Rightarrow> bool"
    and appetite knowledge :: "'f"
    and thing :: "'g"
  assumes "approaches appetite thing"
    "holdsLikeness knowledge thing"
    "\<forall> f g. approaches f g \<longrightarrow> showsPassivity f"
  shows "showsPassivity appetite \<and> holdsLikeness knowledge thing"
  using assms by blast

lemma proper_passion_requires_an_organic_change:
  fixes organChangeRequired properPassion :: "'f \<Rightarrow> bool"
    and will sensitive :: "'f"
  assumes "\<not> organChangeRequired will"
    "organChangeRequired sensitive"
    "\<forall> f. properPassion f \<longrightarrow> organChangeRequired f"
  shows "organChangeRequired sensitive \<and> \<not> properPassion will"
  using assms by blast

end
