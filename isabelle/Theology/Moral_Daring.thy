theory Moral_Daring
  imports Moral_Fear_Effects
begin

lemma fear_and_daring_pair:
  "paired Fear = Some Daring \<and> passion_object Fear = passion_object Daring" by simp

lemma daring_derives_from_hope_of_overcoming:
  fixes dares :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and approachesFor :: "'p \<Rightarrow> 'e \<Rightarrow> 'g \<Rightarrow> bool"
    and hopesFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "dares p e"
    "\<forall> x y. dares x y \<longrightarrow> (\<exists> g. approachesFor x y g)"
    "\<forall> x y g. approachesFor x y g \<longrightarrow> hopesFor x g"
  shows "\<exists> g. approachesFor p e g \<and> hopesFor p g"
  using assms by blast

lemma resources_support_daring_by_expectation:
  fixes experienced aided expectsVictory hopeful emboldened :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "experienced p \<or> aided p"
    "\<forall> x. experienced x \<longrightarrow> expectsVictory x"
    "\<forall> x. aided x \<longrightarrow> expectsVictory x"
    "\<forall> x. expectsVictory x \<longrightarrow> hopeful x"
    "\<forall> x. hopeful x \<longrightarrow> emboldened x"
  shows "emboldened p"
  using assms by blast

lemma surprise_distinguishes_rashness_from_fortitude:
  fixes overlooked considered surprised persists :: "'p \<Rightarrow> bool"
    and rash steady :: "'p"
  assumes "overlooked rash"
    "considered steady"
    "\<forall> x. overlooked x \<longrightarrow> surprised x"
    "\<forall> x. considered x \<longrightarrow> \<not> surprised x"
    "\<forall> x. considered x \<longrightarrow> persists x"
  shows "surprised rash \<and> \<not> surprised steady \<and> persists steady"
  using assms by blast

end
