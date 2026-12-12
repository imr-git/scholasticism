theory Aquinas_SupplementNamesFiguresAndBodilySigns
  imports Aquinas_SupplementRelativeAndAbsolutePrecedence
begin

lemma a_single_named_penalty_excludes_others_only_if_matthews_list_is_exhaustive:
  fixes fire :: "'kind"
    and penalty named :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. named k \<longrightarrow> k = fire"
    "\<forall> k. penalty k \<longrightarrow> named k"
  shows "\<forall> k. penalty k \<longrightarrow> k = fire"
  using assms by auto

lemma a_shared_name_for_purgatorial_and_final_penalties_carries_exclusivity_only_with_a_transfer_of_kinds:
  fixes fire :: "'kind"
    and purgatorial finalPenalty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. purgatorial k \<longrightarrow> k = fire"
    "\<forall> k. finalPenalty k \<longrightarrow> purgatorial k"
  shows "\<forall> k. finalPenalty k \<longrightarrow> k = fire"
  using assms by auto

lemma the_exclusion_of_relief_entails_uniformity_only_if_every_change_of_penalty_gives_relief:
  fixes changes relieved :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. changes k \<longrightarrow> relieved k"
    "\<forall> k. \<not> relieved k"
  shows "\<forall> k. \<not> changes k"
  using assms by auto

lemma treating_the_psalms_sulfur_as_a_distinct_member_of_its_list_blocks_exclusivity_of_fire:
  fixes fire sulfur :: "'kind"
    and signifiesPenalty :: "'kind \<Rightarrow> bool"
  assumes "signifiesPenalty fire \<and> signifiesPenalty sulfur"
    "sulfur \<noteq> fire"
  shows "\<not> (\<forall> k. signifiesPenalty k \<longrightarrow> k = fire)"
  using assms by auto

lemma jobs_two_temperature_terms_supply_a_pair_of_distinct_conditions_under_the_reading_proposed:
  fixes snow heat :: "'kind"
    and described :: "'kind \<Rightarrow> bool"
  assumes "described snow \<and> described heat"
    "snow \<noteq> heat"
  shows "\<exists> x y. x \<noteq> y \<and> described x \<and> described y"
  by (rule exI[where x=snow], rule exI[where x=heat], use assms in auto)

lemma a_manifold_attachment_and_the_corresponding_plurality_of_penalties_require_a_distinction_preserving_correspondence:
  fixes one two :: "'kind"
    and attached :: "'kind \<Rightarrow> bool"
    and recompense :: "'kind \<Rightarrow> 'kind"
    and penal :: "'kind \<Rightarrow> bool"
  assumes "attached one \<and> attached two \<and> one \<noteq> two"
    "\<forall> k. attached k \<longrightarrow> penal (recompense k)"
    "\<forall> x y. recompense x = recompense y \<longrightarrow> x = y"
  shows "\<exists> x y. x \<noteq> y \<and> penal x \<and> penal y"
  by (rule exI[where x="recompense one"], rule exI[where x="recompense two"], use assms in auto)

lemma the_figurative_use_of_fire_for_vehemence_allows_another_affliction_to_fall_under_its_name:
  fixes fire other :: "'kind"
    and severe namedFire :: "'kind \<Rightarrow> bool"
  assumes "severe other \<and> other \<noteq> fire"
    "\<forall> k. severe k \<longrightarrow> namedFire k"
  shows "\<exists> k. namedFire k \<and> k \<noteq> fire"
  using assms by auto

lemma different_ends_of_purification_and_final_penalty_block_the_objections_transfer_of_instruments:
  fixes purgatory finalState :: "'kind"
    and purifies :: "'kind \<Rightarrow> bool"
  assumes "purifies purgatory"
    "\<not> purifies finalState"
  shows "purgatory \<noteq> finalState"
  using assms by auto

lemma a_change_of_sensible_objects_can_bring_pain_without_the_material_rebalancing_that_would_relieve_it:
  fixes event :: "'kind"
    and firstMoves corrupts :: "bool"
    and secondary alters receives disproportionate pains restores :: "'kind \<Rightarrow> bool"
  assumes "\<not> firstMoves"
    "\<forall> k. secondary k \<longrightarrow> firstMoves"
    "\<forall> k. alters k \<longrightarrow> secondary k"
    "corrupts \<longrightarrow> (\<exists> k. alters k)"
    "receives event \<and> disproportionate event"
    "\<forall> k. receives k \<longrightarrow> disproportionate k \<longrightarrow> pains k"
    "\<forall> k. restores k \<longrightarrow> alters k"
  shows "pains event \<and> \<not> restores event"
  using the_cessation_of_material_alteration_leaves_intentional_reception_and_felt_affliction_logically_available[where event=event and firstMoves=firstMoves and corrupts=corrupts and secondary=secondary and alters=alters and receives=receives and disproportionate=disproportionate and pains=pains, OF assms(1-6)] assms(7) by blast

lemma assigning_the_worm_to_flesh_leads_to_a_material_worm_only_under_an_exclusive_causal_rule:
  fixes worm :: "'kind"
    and affectsFlesh material :: "'kind \<Rightarrow> bool"
  assumes "affectsFlesh worm"
    "\<forall> k. affectsFlesh k \<longrightarrow> material k"
  shows "material worm"
  using assms by auto

lemma a_shared_description_as_penalty_of_the_flesh_determines_materiality_only_with_the_same_exclusion:
  fixes fire worm :: "'kind"
    and bodilyPenalty material :: "'kind \<Rightarrow> bool"
  assumes "bodilyPenalty fire \<and> bodilyPenalty worm"
    "\<forall> k. bodilyPenalty k \<longrightarrow> material k"
  shows "material fire \<and> material worm"
  using assms by auto

lemma augustines_three_interpretations_are_distinguished_by_what_they_assign_to_body_and_soul:
  shows "(True,False) \<noteq> (True,True) \<and> (True,False) \<noteq> (False,False)"
  by simp

lemma excluding_the_animal_by_the_prior_incorruption_criterion_leaves_the_identification_with_remorse_an_exegetical_step:
  fixes worm remorse :: "'kind"
    and whole parts form renewed fitsImage :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. renewed k \<longrightarrow> whole k \<or> parts k \<or> form k"
    "\<not> whole worm \<and> \<not> parts worm \<and> \<not> form worm"
    "fitsImage remorse"
  shows "\<not> renewed worm \<and> fitsImage remorse"
  using a_kind_corruptible_in_whole_parts_and_form_fails_all_three_routes_to_incorruption[where mixed=worm and whole=whole and parts=parts and form=form and renewed=renewed, OF assms(1,2)] assms(3) by blast

lemma either_a_transferred_name_or_an_indirect_bodily_effect_can_explain_the_reference_to_flesh:
  fixes transferred indirect verse literalAnimal :: "bool"
  assumes "transferred \<or> indirect"
    "transferred \<longrightarrow> verse"
    "indirect \<longrightarrow> verse"
    "\<not> literalAnimal"
  shows "verse \<and> \<not> literalAnimal"
  using assms by auto

lemma preferring_one_reading_to_a_second_does_not_make_it_the_best_among_three:
  fixes allSpiritual allMaterial mixed :: "nat"
  assumes "allSpiritual < allMaterial"
    "allMaterial < mixed"
  shows "allSpiritual < mixed \<and> \<not> mixed \<le> allMaterial"
  using assms by auto

lemma weeping_can_signify_bodily_resurrection_only_if_one_of_its_relevant_senses_presupposes_a_body:
  fixes disturbance bodilyOperation resurrected :: "bool"
  assumes "disturbance"
    "disturbance \<longrightarrow> bodilyOperation"
    "bodilyOperation \<longrightarrow> resurrected"
  shows "resurrected"
  using assms by auto

lemma the_correspondence_with_an_outward_pleasure_requires_a_bodily_aspect_without_specifying_tears:
  fixes pleasureIn pleasureOut sorrowIn sorrowOut :: "bool"
  assumes "pleasureIn \<and> pleasureOut"
    "pleasureIn \<longrightarrow> sorrowIn"
    "pleasureOut \<longrightarrow> sorrowOut"
  shows "sorrowIn \<and> sorrowOut"
  using assms by auto

lemma a_finite_stock_cannot_support_one_unit_of_unreplenished_loss_at_every_stage:
  fixes stock :: "nat \<Rightarrow> nat"
  assumes "\<forall> n. stock n + n \<le> stock 0"
  shows "False"
  proof -
    have bound: "stock (stock 0+1) + (stock 0+1) \<le> stock 0" using assms by blast
    thus False by arith
  qed

lemma an_outward_disturbance_and_a_discharge_of_tears_have_different_conditions:
  fixes distressed eyesDisturbed discharge generatedFluid :: "bool"
  assumes "distressed \<and> \<not> generatedFluid"
    "distressed \<longrightarrow> eyesDisturbed"
    "discharge \<longrightarrow> generatedFluid"
  shows "eyesDisturbed \<and> \<not> discharge"
  using assms by auto

lemma the_joint_reply_uses_bodily_disturbance_for_the_gloss_and_excludes_fluid_loss_for_the_counterargument:
  fixes distress movement tears fluid :: "bool"
  assumes "distress \<and> \<not> fluid"
    "distress \<longrightarrow> movement"
    "tears \<longrightarrow> fluid"
  shows "movement \<and> \<not> tears"
  using an_outward_disturbance_and_a_discharge_of_tears_have_different_conditions[where distressed=distress and eyesDisturbed=movement and discharge=tears and generatedFluid=fluid, OF assms] .

end
