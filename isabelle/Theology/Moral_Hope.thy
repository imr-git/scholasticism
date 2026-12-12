theory Moral_Hope
  imports Moral_Sorrow_Value
begin

lemma hope_is_narrower_than_desire:
  fixes desired hoped arduous futureGood possible :: "'g \<Rightarrow> bool"
    and easy :: "'g"
  assumes "\<forall> x. hoped x \<longrightarrow> futureGood x \<and> arduous x \<and> possible x"
    "desired easy"
    "\<not> arduous easy"
  shows "desired easy \<and> \<not> hoped easy"
  using assms by blast

lemma hope_is_appetite_following_knowledge:
  fixes hope considers movement appetitive :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. hope x \<longrightarrow> considers x \<and> movement x"
    "\<forall> x. movement x \<longrightarrow> appetitive x"
    "hope a"
  shows "considers a \<and> appetitive a"
  using assms by blast

lemma animal_hope_inferred_from_selective_pursuit:
  fixes pursues judgedReachable :: "'g \<Rightarrow> bool"
    and near distant :: "'g"
  assumes "pursues near"
    "\<not> judgedReachable distant"
    "\<forall> x. pursues x \<longrightarrow> judgedReachable x"
  shows "judgedReachable near \<and> \<not> pursues distant"
  using assms by blast

lemma despair_recedes_from_the_same_good:
  fixes hopes despairs possible :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. hopes x y \<longrightarrow> possible x y"
    "\<forall> x y. despairs x y \<longrightarrow> \<not> possible x y"
    "hopes p g"
  shows "\<not> despairs p g"
  using assms by blast

lemma experience_changes_hope_in_two_ways:
  fixes trained failure actualPower believesPossible hopeful :: "'p \<Rightarrow> bool"
    and successful disappointed :: "'p"
  assumes "trained successful"
    "\<forall> x. trained x \<longrightarrow> actualPower x"
    "failure disappointed"
    "\<forall> x. failure x \<longrightarrow> \<not> believesPossible x"
    "\<forall> x. hopeful x \<longrightarrow> believesPossible x"
  shows "actualPower successful \<and> \<not> hopeful disappointed"
  using assms by blast

lemma inexperience_can_raise_expectation:
  fixes inexperienced expectsPossible seesArduousGood hopeful :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "inexperienced p"
    "seesArduousGood p"
    "\<forall> x. inexperienced x \<longrightarrow> expectsPossible x"
    "\<forall> x. seesArduousGood x \<longrightarrow> expectsPossible x \<longrightarrow> hopeful x"
  shows "hopeful p"
  using assms by blast

lemma loved_good_and_trusted_helper:
  fixes hopesFor lovesGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and hopesThrough lovesHelper :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and expectsAid :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p helper :: "'p"
    and g :: "'g"
  assumes "hopesFor p g"
    "expectsAid p helper g"
    "\<forall> x y. hopesFor x y \<longrightarrow> lovesGood x y"
    "\<forall> x z y. hopesFor x y \<longrightarrow> expectsAid x z y \<longrightarrow> hopesThrough x z"
    "\<forall> x z. hopesThrough x z \<longrightarrow> lovesHelper x z"
  shows "lovesGood p g \<and> lovesHelper p helper"
  using assms by blast

lemma hope_supports_attentive_effort:
  fixes hoped difficult attainable attends persists :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. hoped x \<longrightarrow> difficult x \<and> attainable x"
    "\<forall> x. difficult x \<longrightarrow> attends x"
    "\<forall> x. attainable x \<longrightarrow> persists x"
    "hoped a"
  shows "attends a \<and> persists a"
  using assms by blast

end
