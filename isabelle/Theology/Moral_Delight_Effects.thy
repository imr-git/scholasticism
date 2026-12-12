theory Moral_Delight_Effects
  imports Moral_Delight_Causes
begin

lemma enlargement_of_heart_by_attainment:
  fixes enjoys recognizesGood welcomes enlargedInKnowledge enlargedInAffection :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. enjoys x \<longrightarrow> recognizesGood x \<and> welcomes x"
    "\<forall> x. recognizesGood x \<longrightarrow> enlargedInKnowledge x"
    "\<forall> x. welcomes x \<longrightarrow> enlargedInAffection x"
    "enjoys p"
  shows "enlargedInKnowledge p \<and> enlargedInAffection p"
  using assms by blast

lemma pleasure_in_a_part_can_prompt_desire_for_the_rest:
  fixes enjoys has wants :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and completes :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and first rest :: "'g"
  assumes "enjoys p first"
    "completes rest first"
    "\<not> has p rest"
    "\<forall> x g h. enjoys x g \<longrightarrow> completes h g \<longrightarrow> \<not> has x h \<longrightarrow> wants x h"
  shows "enjoys p first \<and> wants p rest"
  using assms by blast

lemma proper_pleasure_supports_reason_by_attention:
  fixes enjoys attends aided :: "'a \<Rightarrow> bool"
    and reasoning :: "'a"
  assumes "enjoys reasoning"
    "\<forall> x. enjoys x \<longrightarrow> attends x"
    "\<forall> x. attends x \<longrightarrow> aided x"
  shows "aided reasoning"
  using assms by blast

lemma delight_indirectly_perfects_operation:
  fixes enjoys attendsCarefully performsDiligently :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and p :: "'p"
    and act :: "'a"
  assumes "enjoys p act"
    "\<forall> x a. enjoys x a \<longrightarrow> attendsCarefully x a"
    "\<forall> x a. attendsCarefully x a \<longrightarrow> performsDiligently x a"
  shows "performsDiligently p act"
  using assms by blast

end
