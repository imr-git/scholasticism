theory Aquinas_SupplementWorldAndItsUses
  imports Aquinas_SupplementManifestAndEssentialVision
begin

lemma recurrence_of_every_possible_species_would_exclude_a_future_condition_only_if_the_newness_were_in_species:
  fixes nextState :: "'kind"
    and past future :: "'kind \<Rightarrow> bool"
  assumes "\<not> past nextState"
    "\<forall> k. future k \<longrightarrow> past k"
  shows "\<not> future nextState"
  using assms by auto

lemma an_external_moving_alterer_would_be_impossible_for_the_universe_if_every_alteration_required_a_corporeal_external_cause:
  fixes external mobile :: "'kind \<Rightarrow> bool"
    and wholeChanges :: "bool"
  assumes "\<forall> k. mobile k \<longrightarrow> \<not> external k"
    "wholeChanges \<longrightarrow> (\<exists> cause. external cause \<and> mobile cause)"
  shows "\<not> wholeChanges"
  using assms by auto

lemma rest_from_creating_new_natures_excludes_further_perfections_only_under_the_proposed_completeness_of_initial_modes:
  fixes mode :: "'kind"
    and initial possible :: "'kind \<Rightarrow> bool"
  assumes "\<not> initial mode"
    "\<forall> k. possible k \<longrightarrow> initial k"
  shows "\<not> possible mode"
  using assms by auto

lemma a_renewed_order_cannot_be_permanent_if_every_new_condition_is_contrary_to_nature_and_transient:
  fixes renewed :: "'kind"
    and different contraryNature transient lasting :: "'kind \<Rightarrow> bool"
  assumes "different renewed"
    "\<forall> k. different k \<longrightarrow> contraryNature k"
    "\<forall> k. contraryNature k \<longrightarrow> transient k"
    "\<forall> k. transient k \<longrightarrow> \<not> lasting k"
  shows "\<not> lasting renewed"
  using assms by auto

lemma inanimate_nature_cannot_merit_its_own_reward_but_the_objection_needs_every_improvement_to_be_such_a_reward:
  fixes earth :: "'kind"
    and merits newlyPerfected :: "'kind \<Rightarrow> bool"
  assumes "\<not> merits earth"
    "\<forall> x. newlyPerfected x \<longrightarrow> merits x"
  shows "\<not> newlyPerfected earth"
  using assms by auto

lemma the_two_promises_include_a_new_condition_of_both_heaven_and_earth:
  fixes heaven earth :: "'kind"
    and renewed :: "'kind \<Rightarrow> bool"
  assumes "renewed heaven \<and> renewed earth"
    "heaven \<noteq> earth"
  shows "\<exists> x y. x \<noteq> y \<and> renewed x \<and> renewed y"
  using assms by auto

lemma the_fittingness_of_a_dwelling_to_its_inhabitant_connects_human_and_cosmic_renewal:
  fixes human :: "'person"
    and world :: "'kind"
    and livesIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and renewed :: "'person \<Rightarrow> bool"
    and shouldChange :: "'kind \<Rightarrow> bool"
  assumes "livesIn human world"
    "renewed human"
    "\<forall> p k. livesIn p k \<longrightarrow> renewed p \<longrightarrow> shouldChange k"
  shows "shouldChange world"
  using assms by auto

lemma likeness_motivates_desire_for_the_worlds_good_under_the_microcosm_analogy:
  fixes resembles loves desiresGood fulfilledImprovement :: "bool"
  assumes "resembles"
    "resembles \<longrightarrow> loves"
    "loves \<longrightarrow> desiresGood"
    "desiresGood \<longrightarrow> fulfilledImprovement"
  shows "desiresGood \<and> fulfilledImprovement"
  using assms by auto

lemma the_loss_of_nutritive_need_and_direct_intellectual_vision_leave_a_distinct_bodily_role_for_created_signs:
  fixes intellect eye :: "'kind"
    and seesEssence seesSign requiresSignForEssence :: "'kind \<Rightarrow> bool"
  assumes "seesEssence intellect \<and> \<not> requiresSignForEssence intellect"
    "\<not> seesEssence eye \<and> seesSign eye"
  shows "intellect \<noteq> eye \<and> (\<exists> k. seesSign k \<and> \<not> seesEssence k) \<and> \<not> requiresSignForEssence intellect"
  using assms by auto

lemma a_world_can_acquire_a_new_degree_of_perfection_without_a_change_in_its_species:
  fixes species :: "'kind"
    and earlier renewed :: "nat"
  assumes "earlier < renewed"
  shows "(species,earlier) \<noteq> (species,renewed) \<and> fst (species,earlier) = fst (species,renewed)"
  using assms by simp

lemma a_rule_of_return_under_the_sun_is_consistent_with_an_extrinsic_gift_outside_its_scope:
  fixes gift :: "'kind"
    and underSun recurs newGift :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. underSun x \<longrightarrow> recurs x"
    "newGift gift \<and> \<not> recurs gift"
  shows "newGift gift \<and> \<not> underSun gift"
  using assms by auto

lemma a_fixed_volition_prescribing_different_effects_at_different_times_does_not_require_a_changed_volition:
  fixes first last :: "nat"
    and prescription effect :: "nat \<Rightarrow> nat"
  assumes "prescription first \<noteq> prescription last"
    "\<forall> t. effect t = prescription t"
  shows "effect first \<noteq> effect last"
  using assms by metis

lemma an_initial_capacity_to_receive_a_divine_perfection_need_not_be_initial_possession_of_it:
  fixes initially later :: "'kind"
    and capable actual :: "'kind \<Rightarrow> bool"
    and species :: "'kind \<Rightarrow> nat"
  assumes "capable initially \<and> \<not> actual initially \<and> actual later"
    "species initially = species later"
  shows "species initially = species later \<and> \<not> (\<forall> s. capable s \<longrightarrow> actual s) \<and> initially \<noteq> later"
  using assms by auto

lemma a_supernatural_condition_conserved_by_a_permanent_agent_need_not_be_either_intrinsic_or_violent:
  fixes sustains holds :: "nat \<Rightarrow> bool"
    and intrinsic contrary :: "bool"
  assumes "\<not> intrinsic \<and> \<not> contrary"
    "\<forall> n. sustains n"
    "\<forall> n. sustains n \<longrightarrow> holds n"
  shows "(\<forall> n. holds n) \<and> \<not> intrinsic \<and> \<not> contrary"
  using assms by auto

lemma improvement_of_a_garment_on_account_of_its_wearer_refutes_a_universal_self_merit_condition:
  fixes wearer garment :: "'kind"
    and merits improved :: "'kind \<Rightarrow> bool"
    and forWhom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "merits wearer \<and> forWhom garment wearer"
    "improved garment \<and> \<not> merits garment"
  shows "wearer \<noteq> garment \<and> \<not> (\<forall> k. improved k \<longrightarrow> merits k)"
  using assms by auto

end
