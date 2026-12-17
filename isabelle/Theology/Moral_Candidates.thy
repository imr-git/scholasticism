theory Moral_Candidates
  imports Moral_Last_End
begin

definition final_good where "final_good subordinate g \<longleftrightarrow> (\<forall>h. \<not> subordinate g h)"
definition adequate_good where "adequate_good desired supplies g \<longleftrightarrow> (\<forall>x. desired x \<longrightarrow> supplies g x)"

lemma unmet_desire_excludes:
  assumes "desired x" "\<not> supplies g x"
  shows "\<not> adequate_good desired supplies g"
  using assms unfolding adequate_good_def by blast

lemma wealth_instrumental:
  assumes "natural g \<or> artificial g" "\<And>x. natural x \<Longrightarrow> subordinate x life"
    "\<And>x. artificial x \<Longrightarrow> \<exists>n. natural n \<and> subordinate x n"
  shows "\<not> final_good subordinate g"
  using assms unfolding final_good_def by blast

lemma honor_presupposes_excellence:
  assumes "attests honor excellence" "\<And>s e. attests s e \<Longrightarrow> prior e s" "\<And>g. \<not> prior g g"
  shows "honor \<noteq> excellence"
  using assms by blast

lemma fame_can_misidentify:
  assumes "\<exists>p. praised p \<and> \<not> happy p" shows "\<not> (\<forall>p. praised p \<longleftrightarrow> happy p)"
  using assms by blast

lemma power_admits_misuse:
  fixes power perfect_good :: "'g"
  assumes "\<exists>a. issues power a \<and> evil a" "\<And>a. issues perfect_good a \<Longrightarrow> \<not> evil a"
  shows "power \<noteq> perfect_good"
  using assms by blast

lemma bodily_goods_instrumental:
  assumes "bodily b" "\<And>x. bodily x \<Longrightarrow> \<exists>act. operation act \<and> subordinate x act"
  shows "\<not> final_good subordinate b"
  using assms unfolding final_good_def by blast

lemma delight_follows_possession:
  assumes "follows delight possession" "\<And>x y. follows x y \<Longrightarrow> \<not> follows y x"
  shows "delight \<noteq> possession"
  using assms by blast

lemma particular_soul_good_inadequate:
  assumes "inherent g" "\<And>x. inherent x \<Longrightarrow> participated x"
    "\<And>x. participated x \<Longrightarrow> \<exists>y. desired y \<and> \<not> supplies x y"
  shows "\<not> adequate_good desired supplies g"
  using assms unfolding adequate_good_def by blast

lemma only_god_adequate:
  assumes "adequate_good desired supplies g" "\<And>x. x = god \<or> created x"
    "\<And>x. created x \<Longrightarrow> participated x" "\<And>x. participated x \<Longrightarrow> \<exists>y. desired y \<and> \<not> supplies x y"
  shows "g = god"
  using assms unfolding adequate_good_def by blast

end
