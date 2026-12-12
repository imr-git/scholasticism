theory Idolatry_And_Honor
  imports Undue_Forms_Of_Worship
begin

lemma a_represented_creature_can_be_the_undue_recipient_of_divine_honor:
  fixes represents :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and givesDivineHonorTo :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and entitled :: "'p \<Rightarrow> bool"
    and image :: "'s"
    and creature god :: "'p"
  assumes "represents image creature"
    "givesDivineHonorTo image creature"
    "\<forall> p. entitled p \<longrightarrow> p = god"
    "creature \<noteq> god"
  shows "\<exists> p. represents image p \<and> givesDivineHonorTo image p \<and> \<not> entitled p"
  using assms by blast

lemma superiority_over_someone_does_not_establish_a_claim_to_divine_worship:
  fixes superior dueLatria :: "'p \<Rightarrow> bool"
    and ruler god :: "'p"
  assumes "superior ruler"
    "ruler \<noteq> god"
    "\<forall> p. dueLatria p \<longrightarrow> p = god"
  shows "\<not> (\<forall> p. superior p \<longrightarrow> dueLatria p)"
  using assms by blast

lemma gravity_by_object_and_culpability_of_the_agent_can_order_cases_differently:
  fixes graverObject graverForAgent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and idolAct deliberateCorruption :: "'a"
  assumes "graverObject idolAct deliberateCorruption"
    "graverForAgent deliberateCorruption idolAct"
    "\<forall> a c. graverForAgent a c \<longrightarrow> \<not> graverForAgent c a"
  shows "\<not> (\<forall> a c. graverObject a c \<longrightarrow> graverForAgent a c)"
  using assms by blast

lemma disposition_and_completion_need_not_be_the_same_causal_contribution:
  fixes prepares completes :: "'c \<Rightarrow> bool"
    and humanAttachment allegedAgency :: "'c"
  assumes "prepares humanAttachment"
    "\<not> completes humanAttachment"
    "completes allegedAgency"
  shows "\<exists> c d. prepares c \<and> completes d \<and> c \<noteq> d"
  using assms by metis

end
