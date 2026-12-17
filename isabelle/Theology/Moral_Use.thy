theory Moral_Use
  imports Moral_Consent
begin

lemma use_belongs_principally_to_will:
  fixes appliesTo :: "'p \<Rightarrow> 'p \<Rightarrow> 'a \<Rightarrow> bool"
    and executes principalUser :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and will instrument :: "'p"
    and a :: "'a"
  assumes "appliesTo will instrument a"
    "executes instrument a"
    "\<forall> p i x. appliesTo p i x \<longrightarrow> executes i x \<longrightarrow> principalUser p x"
  shows "\<exists> i. executes i a \<and> principalUser will a"
  using assms by blast

lemma use_requires_rational_reference:
  fixes uses controls knowsReference rational :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "\<forall> x. uses x \<longrightarrow> controls x"
    "\<forall> x. controls x \<longrightarrow> knowsReference x"
    "\<forall> x. knowsReference x \<longrightarrow> rational x"
    "uses agent"
  shows "rational agent"
  using assms by blast

lemma an_absolute_end_cannot_be_used_as_a_means:
  fixes appliedFor subordinate :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and last :: "'g"
  assumes "\<forall> x y. appliedFor x y \<longrightarrow> subordinate x y"
    "final_good subordinate last"
  shows "\<not> (\<exists> g. appliedFor last g)"
  using assms unfolding final_good_def by blast

lemma executive_use_follows_choice:
  fixes precedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and considering choice acting :: "'a"
  assumes "precedes considering choice"
    "precedes choice acting"
    "\<forall> x y. precedes x y \<longrightarrow> \<not> precedes y x"
  shows "precedes considering choice \<and> precedes choice acting \<and> considering \<noteq> acting"
  using assms by metis

end
