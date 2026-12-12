theory Moral_Desire
  imports Moral_Hatred
begin

lemma concupiscence_is_sensitive_appetite:
  fixes concupiscence sensitive :: "'a \<Rightarrow> bool"
    and seeks :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and sensible :: "'g \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. concupiscence x \<longrightarrow> (\<exists> g. seeks x g \<and> sensible g)"
    "\<forall> x g. seeks x g \<longrightarrow> sensible g \<longrightarrow> sensitive x"
    "concupiscence a"
  shows "sensitive a"
  using assms by blast

lemma absent_good_moves_present_good_quiets:
  fixes desires enjoys present :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. desires x y \<longrightarrow> \<not> present x y"
    "\<forall> x y. enjoys x y \<longrightarrow> present x y"
    "desires p g"
  shows "\<not> enjoys p g"
  using assms by blast

lemma appetite_can_exceed_natural_requirements:
  fixes envisages desired required :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "envisages p g"
    "\<not> required p g"
    "\<forall> x y. envisages x y \<longrightarrow> desired x y"
  shows "\<exists> x. desired p x \<and> \<not> required p x"
  using assms by blast

lemma recurrence_and_unbounded_acquisition:
  fixes ration :: nat and needed sought :: "nat \<Rightarrow> nat"
  assumes "\<And>day. needed day = ration" "\<And>n. n < sought n"
  shows "(\<forall>day. needed day \<le> ration) \<and> \<not> (\<exists>bound. \<forall>n. sought n \<le> bound)"
  using assms by (metis order_less_le_trans order_less_irrefl order_refl)

end
