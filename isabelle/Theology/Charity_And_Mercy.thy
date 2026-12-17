theory Charity_And_Mercy
  imports Charity_And_Peace
begin

lemma unexpected_harm_can_intensify_the_ground_for_compassion:
  fixes expectedGood suffers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and unexpectedMisfortune :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and sufferer :: "'p"
    and event :: "'e"
  assumes "expectedGood sufferer event"
    "suffers sufferer event"
    "\<forall> p e. expectedGood p e \<longrightarrow> suffers p e \<longrightarrow> unexpectedMisfortune p e"
  shows "\<exists> e. suffers sufferer e \<and> unexpectedMisfortune sufferer e"
  using assms by blast

lemma union_in_love_can_make_anothers_distress_ones_own:
  fixes united :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and suffers sorrows :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and self friend :: "'p"
    and loss :: "'e"
  assumes "united self friend"
    "suffers friend loss"
    "\<forall> p q e. united p q \<longrightarrow> suffers q e \<longrightarrow> sorrows p e"
  shows "sorrows self loss"
  using assms by blast

lemma merciful_relief_can_be_governed_by_reason_and_preserve_justice:
  fixes relievesNeed preservesJustice regulated virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "relievesNeed act"
    "preservesJustice act"
    "\<forall> a. relievesNeed a \<longrightarrow> preservesJustice a \<longrightarrow> regulated a"
    "\<forall> a. regulated a \<longrightarrow> virtuous a"
  shows "virtuous act"
  using assms by blast

lemma the_relation_to_god_and_relief_of_a_neighbor_have_different_priority_scales:
  fixes suppliesDefect lesserService :: "'v \<Rightarrow> bool"
    and priorInRelief higherForHuman :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and mercy charity service :: "'v"
  assumes "suppliesDefect mercy"
    "lesserService service"
    "\<forall> x y. suppliesDefect x \<longrightarrow> lesserService y \<longrightarrow> priorInRelief x y"
    "higherForHuman charity mercy"
  shows "priorInRelief mercy service \<and> higherForHuman charity mercy"
  using assms by blast

end
