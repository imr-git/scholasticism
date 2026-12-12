theory Prudence_Gift_Of_Counsel
  imports Prudence_Counsel_And_Judgment
begin

lemma divine_guidance_can_move_a_rational_agent_through_its_own_inquiry:
  fixes rational movedBySpirit counselsUnderGuidance :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "rational person"
    "movedBySpirit person"
    "\<forall> p. rational p \<longrightarrow> movedBySpirit p \<longrightarrow> counselsUnderGuidance p"
  shows "counselsUnderGuidance person"
  using assms by blast

lemma guidance_by_a_higher_rule_can_perfect_practical_reason:
  fixes divinelyGuided orderedByHigherRule betterDirected :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "divinelyGuided act"
    "\<forall> a. divinelyGuided a \<longrightarrow> orderedByHigherRule a"
    "\<forall> a. orderedByHigherRule a \<longrightarrow> betterDirected a"
  shows "betterDirected act"
  using assms by blast

lemma knowing_the_end_does_not_exhaust_knowledge_of_every_particular_action:
  fixes enjoysEnd :: "'p \<Rightarrow> bool"
    and alreadyKnows mayBeTaught :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and blessed :: "'p"
    and particular :: "'a"
  assumes "enjoysEnd blessed"
    "\<not> alreadyKnows blessed particular"
    "mayBeTaught blessed particular"
  shows "enjoysEnd blessed \<and> (\<exists> a. \<not> alreadyKnows blessed a \<and> mayBeTaught blessed a)"
  using assms by blast

lemma the_gift_can_direct_a_merciful_act_which_mercy_elicits:
  fixes directs elicits :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and counsel mercy :: "'v"
    and assistance :: "'a"
  assumes "directs counsel assistance"
    "elicits mercy assistance"
    "\<not> elicits counsel assistance"
  shows "counsel \<noteq> mercy \<and> directs counsel assistance"
  using assms by metis

end
