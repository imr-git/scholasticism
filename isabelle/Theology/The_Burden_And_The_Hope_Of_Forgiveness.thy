theory The_Burden_And_The_Hope_Of_Forgiveness
  imports Moral_Sorrow_Effects What_The_Four_Kinds_Of_Sorrow_Distinguish
begin

lemma loss_of_present_enjoyment_can_burden_appetite_while_room_for_a_remedy_remains:
  fixes wants presentObstacle enjoys :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and hopes seeksRelief :: "'p \<Rightarrow> bool"
  assumes "wants p good" "presentObstacle p good" "\<And>x g. presentObstacle x g \<Longrightarrow> \<not> enjoys x g" "hopes p"
    "\<And>x g. wants x g \<Longrightarrow> presentObstacle x g \<Longrightarrow> hopes x \<Longrightarrow> seeksRelief x"
  shows "((wants p good \<and> \<not> enjoys p good) \<and> seeksRelief p) \<and> \<not> (\<forall>x g. wants x g \<longrightarrow> \<not> enjoys x g \<longrightarrow> \<not> seeksRelief x)"
  using assms by blast

lemma the_availability_of_hope_distinguishes_two_responses_to_a_present_burden:
  fixes burdened hopes overwhelmed seeks :: "'p \<Rightarrow> bool"
  assumes first: "burdened a \<and> hopes a" and second: "burdened b \<and> overwhelmed b"
    and motive: "\<And>x. burdened x \<Longrightarrow> hopes x \<Longrightarrow> seeks x"
    and extinguishes: "\<forall>x. overwhelmed x \<longrightarrow> \<not> hopes x" and requiresHope: "\<forall>x. seeks x \<longrightarrow> hopes x"
  shows "(burdened a \<and> seeks a) \<and> (burdened b \<and> \<not> seeks b)"
proof -
  have h: "overwhelmed b" using second by blast
  from grief_without_hope_can_suppress_response[where overwhelmed=overwhelmed and hopes=hopes and seeksEscape=seeks and p=b, OF h extinguishes requiresHope] first second motive show ?thesis by blast
qed

lemma an_inwardly_overwhelmed_person_need_not_lose_all_outward_expression:
  fixes noRefuge seeks immobile speaks burdened :: "'p \<Rightarrow> bool"
  assumes distress: "noRefuge speaking \<and> noRefuge silent" and block: "\<And>p. noRefuge p \<Longrightarrow> \<not> seeks p"
    and stillness: "immobile silent" and voice: "\<And>p. immobile p \<Longrightarrow> \<not> speaks p"
    and canSpeak: "speaks speaking" and weight: "\<And>p. noRefuge p \<Longrightarrow> burdened p"
  shows "(burdened speaking \<and> speaks speaking \<and> \<not> seeks speaking) \<and> (burdened silent \<and> \<not> speaks silent) \<and> \<not> (\<forall>p. noRefuge p \<longrightarrow> immobile p)"
proof -
  from failure_to_see_a_refuge_and_the_further_loss_of_outward_action_are_distinct_effects[where noRefuge=noRefuge and escapes=seeks and immobilized=immobile and speaks=speaks and troubled=speaking and overwhelmed=silent, OF distress block stillness voice canSpeak] distress weight show ?thesis by blast
qed

lemma hope_of_remission_can_explain_earnest_action_while_a_penitent_is_burdened:
  fixes regretsFault lacksReconciliation hopesForgiveness takesCare raised burdened :: "'p \<Rightarrow> bool"
  assumes "regretsFault p \<and> lacksReconciliation p" "hopesForgiveness p"
    "\<And>x. regretsFault x \<Longrightarrow> hopesForgiveness x \<Longrightarrow> takesCare x" "\<And>x. takesCare x \<Longrightarrow> raised x"
    "\<And>x. regretsFault x \<Longrightarrow> lacksReconciliation x \<Longrightarrow> burdened x"
  shows "(burdened p \<and> raised p \<and> takesCare p) \<and> \<not> (\<forall>x. burdened x \<longrightarrow> \<not> raised x)"
  using assms by blast

lemma different_spatial_images_can_apply_to_one_loss_of_freedom_of_movement:
  fixes pressed enclosed :: "'b \<Rightarrow> bool" and overcomes noRefuge hindered weighedDown absorbed :: "'p \<Rightarrow> bool"
  assumes "(pressed load \<and> \<not> enclosed load) \<and> (enclosed swallowed \<and> \<not> pressed swallowed)"
    "overcomes p" "\<And>x. overcomes x \<Longrightarrow> noRefuge x" "\<And>x. noRefuge x \<Longrightarrow> hindered x"
    "\<And>x. hindered x \<Longrightarrow> weighedDown x" "\<And>x. overcomes x \<Longrightarrow> noRefuge x \<Longrightarrow> absorbed x"
  shows "(\<not> (\<forall>b. pressed b \<longrightarrow> enclosed b) \<and> \<not> (\<forall>b. enclosed b \<longrightarrow> pressed b)) \<and> (weighedDown p \<and> absorbed p)"
  using assms by blast

lemma restricted_outward_pursuit_can_explain_both_weight_and_constriction:
  fixes burdened movesFreely withdraws constricted physicallySmaller :: "'p \<Rightarrow> bool"
  assumes "burdened p" "\<And>x. burdened x \<Longrightarrow> \<not> movesFreely x" "\<And>x. \<not> movesFreely x \<Longrightarrow> withdraws x"
    "\<And>x. withdraws x \<Longrightarrow> constricted x" "\<not> physicallySmaller p"
  shows "(\<not> movesFreely p \<and> constricted p) \<and> \<not> (\<forall>x. constricted x \<longrightarrow> physicallySmaller x)"
  using assms by blast

end
