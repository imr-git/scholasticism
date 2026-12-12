theory Faith_Knowledge
  imports Faith_Understanding
begin

lemma perfect_assent_needs_discrimination_as_well_as_apprehension:
  fixes perfectAssent grasps discerns giftOfKnowledge :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "perfectAssent a"
    "\<forall> x. perfectAssent x \<longrightarrow> grasps x \<and> discerns x"
    "\<forall> x. discerns x \<longrightarrow> giftOfKnowledge x"
  shows "grasps a \<and> giftOfKnowledge a"
  using assms by blast

lemma judgment_by_secondary_causes_distinguishes_knowledge_from_wisdom:
  fixes criterion :: "'g \<Rightarrow> 'c"
    and wisdom knowledge :: "'g"
  assumes "criterion wisdom \<noteq> criterion knowledge"
  shows "wisdom \<noteq> knowledge"
  using assms by metis

lemma speculative_judgment_guides_action_through_faith_working_in_love:
  fixes rightlyBelieved :: "'c \<Rightarrow> bool"
    and applies directs :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and teaching :: "'c"
    and deed :: "'a"
  assumes "rightlyBelieved teaching"
    "applies teaching deed"
    "\<forall> c a. rightlyBelieved c \<longrightarrow> applies c a \<longrightarrow> directs c a"
  shows "directs teaching deed"
  using assms by blast

lemma a_right_estimate_of_creatures_can_give_rise_to_mourning:
  fixes judgesCreatures recognizesLoss mourns :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "judgesCreatures a"
    "\<forall> x. judgesCreatures x \<longrightarrow> recognizesLoss x"
    "\<forall> x. recognizesLoss x \<longrightarrow> mourns x"
  shows "mourns a"
  using assms by blast

end
