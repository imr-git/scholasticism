theory Aquinas_RankingTheIntellectAndWillInThemselvesAndInRelationToTheirObjects
  imports Aquinas_ParticularGoodsDemonstrationAndAdherenceInTheVisionOfGod
begin

lemma priority_as_a_final_cause_is_not_a_rule_ordering_every_power_by_the_dignity_of_its_formal_object:
  fixes truth good :: "'kind"
    and desirable intelligible :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "desirable good truth"
    "intelligible truth good"
    "\<forall> x y. intelligible x y \<longrightarrow> \<not> intelligible y x"
  shows "(desirable good truth \<and> intelligible truth good) \<and> \<not> (\<forall> x y. desirable x y \<longrightarrow> intelligible x y)"
  proof -
  note h = the_relative_orders_of_desirable_and_intelligible_objects_can_be_reversed[where truth=truth and good=good and priorAsDesirable=desirable and priorAsIntelligible=intelligible, OF assms]
  show ?thesis using h assms by blast
qed

lemma later_in_a_learning_sequence_and_later_in_a_causal_sequence_do_not_impose_one_order_of_dignity:
  fixes sensation thought willing :: "'kind"
    and time rank :: "'kind \<Rightarrow> nat"
  assumes "time sensation < time thought \<and> rank sensation < rank thought"
    "time thought < time willing"
    "rank willing < rank thought"
  shows "(time sensation < time thought \<and> rank sensation < rank thought) \<and> \<not> (\<forall> x y. time x < time y \<longrightarrow> rank x < rank y)"
  proof -
  have n: "\<not> rank thought < rank willing" using assms(3) by auto
  show ?thesis using n assms by blast
qed

lemma pauls_conditional_excludes_sufficiency_of_faith_and_knowledge_alone_without_distinguishing_every_pair_of_faculties:
  fixes speaker :: "'person"
    and knows hasFaith charity standing :: "'person \<Rightarrow> bool"
  assumes "knows speaker \<and> hasFaith speaker"
    "\<not> charity speaker"
    "\<forall> p. standing p \<longrightarrow> charity p"
  shows "(knows speaker \<and> hasFaith speaker \<and> \<not> standing speaker) \<and> \<not> (\<forall> p. knows p \<longrightarrow> hasFaith p \<longrightarrow> standing p)"
  using assms by blast

lemma the_noblest_capacity_and_its_proper_virtuous_activity_supply_aristotles_reason_for_preferring_contemplation:
  fixes intellect contemplation :: "'kind"
    and highest virtuousActivity happiness :: "'kind \<Rightarrow> bool"
    and properTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "highest intellect"
    "properTo contemplation intellect \<and> virtuousActivity contemplation"
    "\<forall> a p. properTo a p \<longrightarrow> highest p \<longrightarrow> virtuousActivity a \<longrightarrow> happiness a"
  shows "happiness contemplation \<and> (\<exists> p. highest p \<and> properTo contemplation p)"
  using assms by blast

lemma the_absolute_comparison_of_faculties_depends_on_their_proper_objects_and_the_source_premise_about_simplicity:
  fixes intellect will :: "'person"
    and properObject :: "'person \<Rightarrow> 'kind"
    and abstraction nobility :: "'kind \<Rightarrow> nat"
    and dignity :: "'person \<Rightarrow> nat"
  assumes "abstraction (properObject will) < abstraction (properObject intellect)"
    "\<forall> x y. abstraction x < abstraction y \<longrightarrow> nobility x < nobility y"
    "\<forall> p q. nobility (properObject p) < nobility (properObject q) \<longrightarrow> dignity p < dignity q"
  shows "nobility (properObject will) < nobility (properObject intellect) \<and> dignity will < dignity intellect"
  using assms by blast

lemma the_dignity_of_one_sound_source_can_reverse_a_comparison_made_from_colour_and_sound_as_formal_objects:
  fixes sound colour :: "'kind"
    and kindRank bearerRank :: "'kind \<Rightarrow> nat"
  assumes "kindRank sound < kindRank colour"
    "bearerRank colour < bearerRank sound"
  shows "(kindRank sound < kindRank colour \<and> bearerRank colour < bearerRank sound) \<and> \<not> (\<forall> x y. kindRank x < kindRank y \<longrightarrow> bearerRank x < bearerRank y)"
  proof -
  have n: "\<not> bearerRank sound < bearerRank colour" using assms(2) by auto
  show ?thesis using n assms by blast
qed

lemma the_terminus_in_the_knower_and_the_terminus_in_the_loved_object_supply_different_terms_of_comparison:
  fixes knower objectOfLove endOfLove endOfKnowing :: "'kind"
    and goodAt trueAt :: "'kind \<Rightarrow> bool"
  assumes "endOfLove = objectOfLove"
    "endOfKnowing = knower"
    "goodAt endOfLove \<and> trueAt endOfKnowing"
    "knower \<noteq> objectOfLove"
  shows "(goodAt objectOfLove \<and> trueAt knower) \<and> endOfLove \<noteq> endOfKnowing"
  proof -
  note h = a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects[where knower=knower and objectOfDesire=objectOfLove and endOfDesire=endOfLove and endOfKnowledge=endOfKnowing and goodAt=goodAt and trueAt=trueAt, OF assms]
  show ?thesis using h by blast
qed

lemma love_of_god_and_knowledge_of_a_bodily_good_can_each_have_precedence_in_the_respective_comparison:
  fixes god bodily :: "'kind"
    and above below favorLove favorKnowledge :: "'kind \<Rightarrow> bool"
  assumes "above god"
    "below bodily"
    "\<forall> x. above x \<longrightarrow> favorLove x"
    "\<forall> x. below x \<longrightarrow> favorKnowledge x"
    "\<forall> x. favorLove x \<longrightarrow> \<not> favorKnowledge x"
  shows "(favorLove god \<and> favorKnowledge bodily) \<and> \<not> (\<forall> x. favorKnowledge x) \<and> \<not> (\<forall> x. favorLove x)"
  proof -
  note h = love_and_knowledge_are_ranked_by_their_objects_and_modes[where god=god and material=bodily and aboveSoul=above and belowSoul=below and preferLoving=favorLove and preferKnowing=favorKnowledge, OF assms(1-4)]
  show ?thesis using h assms(5) by blast
qed

lemma the_good_can_be_known_as_true_and_truth_itself_can_be_desired_as_the_intellects_good:
  fixes truth good :: "'kind"
    and knowable desirable :: "'kind \<Rightarrow> bool"
    and understands longsFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knowable good"
    "desirable truth"
    "\<forall> k. knowable k \<longrightarrow> understands truth k"
    "\<forall> k. desirable k \<longrightarrow> longsFor good k"
  shows "understands truth good \<and> longsFor good truth"
  using assms by blast

lemma potency_before_act_in_one_learners_history_and_act_before_potency_in_explanation_can_both_hold:
  fixes potency act :: "'kind"
    and time explanatoryRank :: "'kind \<Rightarrow> nat"
  assumes "time potency < time act"
    "explanatoryRank act < explanatoryRank potency"
  shows "(time potency < time act \<and> explanatoryRank act < explanatoryRank potency) \<and> \<not> (\<forall> x y. time x < time y \<longrightarrow> explanatoryRank x < explanatoryRank y)"
  proof -
  have n: "\<not> explanatoryRank potency < explanatoryRank act" using assms(2) by auto
  show ?thesis using n assms by blast
qed

lemma the_superiority_of_charitys_relation_to_god_leaves_open_the_intrinsic_order_of_the_two_powers:
  fixes charity knowledge :: "'person"
    and will intellect :: "'kind"
    and faculty :: "'person \<Rightarrow> 'kind"
    and towardsGod :: "'person \<Rightarrow> nat"
    and intrinsic :: "'kind \<Rightarrow> nat"
  assumes "towardsGod knowledge < towardsGod charity"
    "faculty charity = will \<and> faculty knowledge = intellect"
    "intrinsic will < intrinsic intellect"
  shows "(towardsGod knowledge < towardsGod charity \<and> intrinsic (faculty charity) < intrinsic (faculty knowledge)) \<and> \<not> (\<forall> x y. towardsGod x < towardsGod y \<longrightarrow> intrinsic (faculty x) < intrinsic (faculty y))"
  proof -
  have p: "intrinsic (faculty charity) < intrinsic (faculty knowledge)" using assms by simp
  have n: "\<not> intrinsic (faculty knowledge) < intrinsic (faculty charity)" using p by auto
  show ?thesis using p n assms(1) by blast
qed

end
