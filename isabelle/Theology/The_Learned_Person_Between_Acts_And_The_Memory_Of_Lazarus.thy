theory The_Learned_Person_Between_Acts_And_The_Memory_Of_Lazarus
  imports Moral_Virtues_In_Glory Aquinas_WhatRemainsInAnIntellectBetweenTwoActsOfUnderstanding Aquinas_ReflectiveKnowledge
begin

lemma what_paul_says_can_be_abolished_while_the_intelligible_form_is_retained:
  fixes form image :: "'d"
  assumes "inIntellect form" "bodily image"
    "\<forall>d. inIntellect d \<longrightarrow> persists d" "\<forall>d. bodily d \<longrightarrow> \<not> persists d"
  shows "(persists form \<and> \<not> persists image) \<and> form \<noteq> image"
proof -
  have contrast: "persists form \<and> \<not> persists image" by (rule intelligible_form_survives_loss_of_bodily_images[where retainedInIntellect=inIntellect and dependsOnBody=bodily and persists=persists and species=form and image=image, OF assms])
  then show ?thesis by auto
qed

lemma ordering_bodily_changes_does_not_force_loss_in_every_subject:
  "\<exists>(severity :: bool \<Rightarrow> nat) (loses :: bool \<Rightarrow> bool \<Rightarrow> bool).
    severity False < severity True \<and> loses False False \<and> loses True False \<and> \<not> loses True True \<and>
    \<not> (\<forall>a b s. severity a < severity b \<longrightarrow> loses a False \<longrightarrow> loses b s)"
  by (rule exI[where x="\<lambda>death. if death then (2::nat) else 1"],
      rule exI[where x="\<lambda>_ s. s = False"], auto)

lemma the_remembrance_of_a_past_life_supports_a_fortiori_survival_only_with_a_stability_rule:
  assumes "survives particular" "firmer universal particular"
    "\<And>a b. firmer a b \<Longrightarrow> survives b \<Longrightarrow> survives a"
  shows "survives universal \<and> \<not> (\<forall>a. firmer a particular \<longrightarrow> \<not> survives a)"
  using assms by blast

lemma readiness_for_a_fresh_reception_is_consistent_with_loss_of_a_sensory_store:
  assumes thesis: "\<forall>x. present x \<longrightarrow> thought x" and rest: "\<not> thought f" and training: "practised f"
    and acquire: "\<forall>x. practised x \<longrightarrow> ready x" and loss: "\<not> imageSurvives f"
  shows "(ready f \<and> \<not> present f \<and> \<not> imageSurvives f) \<and> \<not> (\<forall>x. ready x \<longrightarrow> present x)"
proof -
  have distinct: "(ready f \<and> \<not> present f) \<and> \<not> (\<forall>x. ready x \<longrightarrow> present x)"
    by (rule avicenna_distinguishes_a_sensory_store_from_a_readiness_to_receive_an_intelligible_form_again[where form=f and present=present and thought=thought and practised=practised and ready=ready, OF thesis rest training acquire])
  from distinct loss show ?thesis by blast
qed

lemma a_learned_person_between_acts_refutes_retention_only_during_consideration:
  assumes "learnt f" "\<not> considers f" "\<And>x. learnt x \<Longrightarrow> retains x" "\<And>x. retains x \<Longrightarrow> canConsider x"
  shows "(retains f \<and> canConsider f \<and> \<not> considers f) \<and> \<not> (\<forall>x. retains x \<longrightarrow> considers x)"
  using assms by blast

lemma a_different_mode_of_exercise_defeats_the_unrestricted_phantasm_requirement:
  fixes f :: "'d" and embodied separated :: "'m"
  assumes held: "retained f" and newMode: "\<forall>x. retained x \<longrightarrow> knowable x separated"
    and oldNeeds: "needsImage embodied" and newFree: "\<not> needsImage separated"
  shows "(knowable f separated \<and> embodied \<noteq> separated) \<and> \<not> (\<forall>m. knowable f m \<longrightarrow> needsImage m)"
proof -
  have distinction: "knowable f separated \<and> embodied \<noteq> separated"
    by (rule retained_species_support_knowledge_in_a_new_mode[where species=f and earlier=embodied and later=separated and retainedAcross=retained and knowableUnder=knowable and requiresPhantasm=needsImage, OF held newMode oldNeeds newFree])
  from distinction newFree show ?thesis by blast
qed

lemma if_all_dormant_stores_are_bodily_none_survives_the_loss_of_every_organ:
  assumes "\<And>s. sensory s \<Longrightarrow> \<not> survives s"
  shows "((\<forall>s. store s \<longrightarrow> sensory s) \<longrightarrow> \<not> (\<exists>s. store s \<and> survives s)) \<and>
    ((\<exists>s. store s \<and> survives s) \<longrightarrow> \<not> (\<forall>s. store s \<longrightarrow> sensory s))"
  using assms by blast

end
