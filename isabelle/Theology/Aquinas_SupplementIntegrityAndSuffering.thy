theory Aquinas_SupplementIntegrityAndSuffering
  imports Aquinas_SupplementBrightnessAndVisibility Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma an_unremitted_fault_would_require_retention_of_the_same_defect_only_if_its_removal_entailed_remission:
  fixes subject :: "'person"
    and loss :: "'kind"
    and earthly removed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and forgiven :: "'person \<Rightarrow> bool"
  assumes "earthly subject loss"
    "\<not> forgiven subject"
    "\<forall> x f. earthly x f \<longrightarrow> removed x f \<longrightarrow> forgiven x"
  shows "\<not> removed subject loss"
  using assms by auto

lemma the_symmetry_with_complete_felicity_requires_preserving_each_individual_contributor_to_misery:
  fixes defect :: "'kind"
    and contributes retained :: "'kind \<Rightarrow> bool"
    and finalMisery :: "bool"
  assumes "finalMisery"
    "contributes defect"
    "\<forall> f. finalMisery \<longrightarrow> contributes f \<longrightarrow> retained f"
  shows "retained defect"
  using assms by auto

lemma retention_of_slowness_transfers_to_an_impairment_only_under_the_proposed_common_treatment_of_defects:
  fixes slowness impairment :: "'kind"
    and defect remains :: "'kind \<Rightarrow> bool"
  assumes "defect slowness \<and> defect impairment"
    "remains slowness"
    "\<forall> x y. defect x \<longrightarrow> defect y \<longrightarrow> remains x \<longrightarrow> remains y"
  shows "remains impairment"
  using assms by auto

lemma a_gloss_applying_incorruption_to_all_the_dead_restores_every_member_required_for_integrity:
  fixes member :: "'kind"
    and necessary present :: "'kind \<Rightarrow> bool"
    and deadSinner covered :: "bool"
  assumes "deadSinner"
    "deadSinner \<longrightarrow> covered"
    "covered \<longrightarrow> (\<forall> m. necessary m \<longrightarrow> present m)"
    "necessary member"
  shows "present member"
  using perfect_restoration_requires_the_presence_of_each_member_counted_as_necessary_to_integrity[where organ=member and necessary=necessary and present=present] assms by blast

lemma a_requirement_of_sensation_in_every_member_excludes_a_defect_that_would_prevent_sensation_in_some_member:
  fixes impaired :: "bool"
    and senses :: "'kind \<Rightarrow> bool"
  assumes "\<forall> m. senses m"
    "impaired \<longrightarrow> (\<exists> m. \<not> senses m)"
  shows "\<not> impaired"
  using assms by auto

lemma retaining_prior_impairments_as_an_extra_penalty_can_reverse_the_order_required_by_proportion_to_fault:
  fixes lesser graver :: "'person"
    and fault formerBurden finalBurden :: "'person \<Rightarrow> nat"
  assumes "fault lesser < fault graver"
    "formerBurden graver < formerBurden lesser"
    "\<forall> x y. fault x < fault y \<longrightarrow> finalBurden x \<le> finalBurden y"
  shows "\<not> (\<forall> x. finalBurden x = formerBurden x)"
  using assms(1,2) assms(3)[rule_format, of lesser graver] by (metis not_less)

lemma an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles:
  fixes fever weight :: "'kind"
    and weakened followsNature remains :: "'kind \<Rightarrow> bool"
  assumes "weakened fever \<and> followsNature weight"
    "\<forall> x. weakened x \<longrightarrow> \<not> remains x"
    "\<forall> x. followsNature x \<longrightarrow> remains x"
  shows "\<not> remains fever \<and> remains weight \<and> fever \<noteq> weight"
  using assms by blast

lemma temporal_jurisdiction_sets_an_endpoint_for_its_penalty_even_if_the_underlying_fault_remains:
  fixes before after bound :: "nat"
    and temporal finalLiability :: "nat \<Rightarrow> bool"
  assumes "temporal before"
    "bound < after"
    "\<forall> t. temporal t \<longrightarrow> t \<le> bound"
    "finalLiability after"
  shows "temporal before \<and> \<not> temporal after \<and> finalLiability after"
  using assms(1,2,4) assms(3)[rule_format, of after] by arith

lemma misery_as_a_privation_presupposes_a_subject_still_good_in_some_respect:
  fixes person :: "'person"
    and due :: "'kind"
    and evil capacity :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodSubject :: "'person \<Rightarrow> bool"
  assumes "evil person due"
    "\<forall> x f. evil x f \<longrightarrow> capacity x f"
    "\<forall> x f. capacity x f \<longrightarrow> goodSubject x"
  shows "goodSubject person \<and> \<not> (\<forall> x f. evil x f \<longrightarrow> \<not> goodSubject x)"
  using the_subject_of_a_privation_is_good_in_a_respect[where evilIn=evil and dueCapacity=capacity and goodSubject=goodSubject] assms by blast

lemma the_reply_to_the_slowness_analogy_uses_its_distinct_ground_in_natural_principles:
  fixes impairment slowness :: "'kind"
    and weakened intrinsic remains :: "'kind \<Rightarrow> bool"
  assumes "weakened impairment \<and> intrinsic slowness"
    "\<forall> x. weakened x \<longrightarrow> \<not> remains x"
    "\<forall> x. intrinsic x \<longrightarrow> remains x"
  shows "remains slowness \<and> \<not> remains impairment"
  using an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles[where fever=impairment and weight=slowness and weakened=weakened and followsNature=intrinsic and remains=remains] assms by blast

lemma the_inference_from_numerical_identity_to_corruptibility_depends_on_an_unconditional_rule_about_contraries:
  fixes sameIndividual sameSpecies contraryComposition decays :: "bool"
  assumes "sameIndividual"
    "sameIndividual \<longrightarrow> sameSpecies"
    "sameSpecies \<longrightarrow> contraryComposition"
    "contraryComposition \<longrightarrow> decays"
  shows "sameSpecies \<and> decays"
  using assms by auto

lemma eliminating_intrinsic_nature_and_glory_would_settle_incorruptibility_only_if_the_two_were_exhaustive:
  fixes incorrupt intrinsic glory :: "bool"
  assumes "incorrupt \<longrightarrow> intrinsic \<or> glory"
    "\<not> intrinsic"
    "\<not> glory"
  shows "\<not> incorrupt"
  using assms by auto

lemma the_ranking_of_death_as_the_greatest_penalty_requires_a_further_principle_to_make_it_occur:
  fixes death :: "'kind"
    and gravity :: "'kind \<Rightarrow> nat"
    and occurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. gravity x \<le> gravity death"
    "\<forall> p. (\<forall> x. gravity x \<le> gravity p) \<longrightarrow> occurs p"
  shows "occurs death"
  using assms(1) assms(2)[rule_format, of death] by blast

lemma a_futile_search_for_death_provides_a_counterinstance_to_mortality_on_demand:
  fixes witness :: "'person"
    and seeks reachesEnd :: "'person \<Rightarrow> bool"
  assumes "seeks witness \<and> \<not> reachesEnd witness"
  shows "\<not> (\<forall> x. seeks x \<longrightarrow> reachesEnd x)"
  using assms by auto

lemma perpetual_bodily_punishment_excludes_a_time_after_which_its_bodily_subject_is_absent:
  fixes suffers existsAt :: "nat \<Rightarrow> bool"
  assumes "\<forall> t. suffers t"
    "\<forall> t. suffers t \<longrightarrow> existsAt t"
  shows "\<not> (\<exists> t. \<forall> n. t < n \<longrightarrow> \<not> existsAt n)"
  proof
  assume "\<exists>t. \<forall>n. t < n \<longrightarrow> \<not> existsAt n"
  then obtain t where ended: "\<forall>n. t < n \<longrightarrow> \<not> existsAt n" by blast
  have "existsAt (Suc t)" using assms(1)[rule_format, of "Suc t"] assms(2)[rule_format, of "Suc t"] by blast
  with ended show False by auto
qed

lemma the_loss_of_the_first_alterer_blocks_every_corruption_that_requires_an_active_secondary_cause:
  fixes firstMoves :: "bool"
    and secondary alters :: "'kind \<Rightarrow> bool"
    and corruption :: "bool"
  assumes "\<not> firstMoves"
    "\<forall> k. secondary k \<longrightarrow> firstMoves"
    "\<forall> k. alters k \<longrightarrow> secondary k"
    "corruption \<longrightarrow> (\<exists> k. alters k)"
  shows "(\<forall> k. \<not> alters k) \<and> \<not> corruption"
  using assms by auto

lemma cessation_of_the_mover_and_restraint_of_contraries_are_distinct_sufficient_ways_of_blocking_decay:
  fixes moving restrained decays :: "bool"
  assumes "decays \<longrightarrow> moving"
    "decays \<longrightarrow> \<not> restrained"
  shows "(\<not> moving \<longrightarrow> \<not> decays) \<and> (restrained \<longrightarrow> \<not> decays)"
  using assms by auto

lemma the_conditional_rule_about_contraries_preserves_both_the_philosophers_case_and_the_eschatological_exception:
  fixes current future :: "'kind"
    and moving contrary unrestrained decays :: "'kind \<Rightarrow> bool"
  assumes "moving current \<and> contrary current \<and> unrestrained current"
    "\<forall> k. moving k \<longrightarrow> contrary k \<longrightarrow> unrestrained k \<longrightarrow> decays k"
    "contrary future"
    "\<not> moving future"
    "\<forall> k. decays k \<longrightarrow> moving k"
  shows "decays current \<and> contrary future \<and> \<not> decays future"
  using assms(1,3,4) assms(2)[rule_format, of current] assms(5)[rule_format, of future] by blast

lemma an_external_absence_explaining_actual_preservation_does_not_supply_an_intrinsic_gift:
  fixes body :: "'kind"
    and firstAbsent preserved innerGift :: "'kind \<Rightarrow> bool"
  assumes "firstAbsent body"
    "\<forall> x. firstAbsent x \<longrightarrow> preserved x"
    "\<not> innerGift body"
  shows "preserved body \<and> \<not> (\<forall> x. preserved x \<longrightarrow> innerGift x)"
  using the_same_external_prevention_can_occur_without_the_intrinsic_gift_it_is_supposed_to_explain[where current=body and externallyPreserved=preserved and hasGift=innerGift] assms by blast

lemma death_can_remove_the_subjects_life_and_terminate_its_pain_under_two_different_orderings:
  fixes endNow continueOn :: "'kind"
    and life pain :: "'kind \<Rightarrow> nat"
  assumes "life endNow < life continueOn"
    "pain endNow < pain continueOn"
  shows "\<not> (\<forall> x y. life x < life y \<longrightarrow> pain y \<le> pain x)"
  using assms by (metis not_less)

lemma a_finite_stock_cannot_lose_a_fixed_positive_unit_at_every_stage_without_exhaustion:
  fixes initial :: "nat"
    and stock :: "nat \<Rightarrow> nat"
  assumes "\<forall> n. stock n + n \<le> initial"
  shows "False"
  using assms[rule_format, of "Suc initial"] by arith

lemma assimilation_to_fire_predicts_consumption_only_when_the_likeness_is_materially_realized:
  fixes affected likeness material consumed :: "bool"
  assumes "affected \<longrightarrow> likeness"
    "likeness \<longrightarrow> material"
    "material \<longrightarrow> consumed"
    "\<not> consumed"
  shows "\<not> affected"
  using assms by auto

lemma the_salamander_analogy_needs_an_injury_condition_for_all_bodily_affliction:
  fixes animal raised :: "'kind"
    and injured afflicted :: "'kind \<Rightarrow> bool"
  assumes "\<not> injured animal \<and> \<not> injured raised"
    "\<forall> x. afflicted x \<longrightarrow> injured x"
  shows "\<not> afflicted animal \<and> \<not> afflicted raised"
  using assms by auto

lemma transferring_a_fatal_pain_threshold_across_states_conflicts_with_continued_bodily_union:
  fixes threshold present future :: "nat"
    and separates :: "nat \<Rightarrow> bool"
  assumes "threshold \<le> present"
    "present < future"
    "\<forall> n. threshold \<le> n \<longrightarrow> separates n"
    "\<not> separates future"
  shows "False"
  using assms(1,2,4) assms(3)[rule_format, of future] by arith

lemma a_restriction_to_the_good_in_the_gloss_excludes_the_gift_of_glorious_impassibility_in_a_different_subject:
  fixes subject :: "'person"
    and good gloriousImmunity incorrupt :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. gloriousImmunity x \<longrightarrow> good x"
    "\<not> good subject"
    "incorrupt subject"
  shows "incorrupt subject \<and> \<not> gloriousImmunity subject"
  using assms by auto

lemma bodily_cooperation_yields_susceptibility_to_punishment_only_if_the_body_itself_shares_the_recompense:
  fixes body :: "'kind"
    and participated penalized canSuffer :: "'kind \<Rightarrow> bool"
  assumes "participated body"
    "\<forall> x. participated x \<longrightarrow> penalized x"
    "\<forall> x. penalized x \<longrightarrow> canSuffer x"
  shows "penalized body \<and> canSuffer body"
  using assms by auto

lemma the_cessation_of_material_alteration_leaves_intentional_reception_and_felt_affliction_logically_available:
  fixes event :: "'kind"
    and firstMoves corrupts :: "bool"
    and secondary alters receives disproportionate pains :: "'kind \<Rightarrow> bool"
  assumes "\<not> firstMoves"
    "\<forall> k. secondary k \<longrightarrow> firstMoves"
    "\<forall> k. alters k \<longrightarrow> secondary k"
    "corrupts \<longrightarrow> (\<exists> k. alters k)"
    "receives event \<and> disproportionate event"
    "\<forall> k. receives k \<longrightarrow> disproportionate k \<longrightarrow> pains k"
  shows "\<not> corrupts \<and> \<not> alters event \<and> pains event"
  using the_loss_of_the_first_alterer_blocks_every_corruption_that_requires_an_active_secondary_cause[where firstMoves=firstMoves and secondary=secondary and alters=alters and corruption=corrupts] assms(1,2,3,4,5) assms(6)[rule_format, of event] by blast

lemma a_rule_requiring_substantial_loss_from_material_alteration_cannot_be_extended_to_intentional_reception_alone:
  fixes event :: "'kind"
    and afflicts alters losesSubstance :: "'kind \<Rightarrow> bool"
  assumes "afflicts event"
    "\<not> alters event"
    "\<forall> k. losesSubstance k \<longrightarrow> alters k"
  shows "\<not> (\<forall> k. afflicts k \<longrightarrow> losesSubstance k)"
  using assms by auto

lemma a_shared_likeness_can_pass_from_a_material_agent_to_a_recipient_in_another_mode:
  fixes plan house wall pupil :: "'kind"
    and conveys :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and material :: "'kind \<Rightarrow> bool"
  assumes "conveys plan house \<and> \<not> material plan \<and> material house"
    "conveys wall pupil \<and> material wall \<and> \<not> material pupil"
  shows "(\<exists> x y. conveys x y \<and> \<not> material x \<and> material y) \<and> (\<exists> x y. conveys x y \<and> material x \<and> \<not> material y) \<and> \<not> (\<forall> x y. conveys x y \<longrightarrow> (material x \<longleftrightarrow> material y))"
  using assms by blast

lemma surviving_for_a_time_does_not_establish_permanent_resistance_and_discord_can_offend_without_corrupting_an_organ:
  fixes untilTime :: "nat"
    and survives :: "nat \<Rightarrow> bool"
    and discord :: "'kind"
    and offends damagesOrgan :: "'kind \<Rightarrow> bool"
  assumes "survives untilTime"
    "\<exists> t. untilTime < t \<and> \<not> survives t"
    "offends discord \<and> \<not> damagesOrgan discord"
  shows "survives untilTime \<and> \<not> (\<forall> t. survives t) \<and> \<not> (\<forall> k. offends k \<longrightarrow> damagesOrgan k)"
  using assms by blast

lemma the_absence_of_a_required_somatic_change_blocks_separation_at_every_degree_of_felt_pain:
  fixes alters separates :: "nat \<Rightarrow> bool"
  assumes "\<forall> intensity. separates intensity \<longrightarrow> alters intensity"
    "\<forall> intensity. \<not> alters intensity"
  shows "\<not> (\<exists> intensity. separates intensity)"
  using assms by auto

lemma restoration_of_nature_excludes_a_retention_account_that_resurrection_and_punishment_alone_leave_open:
  fixes retained repaired actual :: "'description"
    and fever weight :: "'feature"
    and ownFlesh punished :: "'description \<Rightarrow> bool"
    and remains :: "'description \<Rightarrow> 'feature \<Rightarrow> bool"
    and weakened followsNature :: "'feature \<Rightarrow> bool"
  assumes flesh: "ownFlesh retained \<and> ownFlesh repaired"
    and sentence: "punished retained \<and> punished repaired"
    and difference: "remains retained fever \<and> \<not> remains repaired fever"
    and examples: "weakened fever \<and> followsNature weight"
    and restoration: "\<forall>f. weakened f \<longrightarrow> \<not> remains actual f"
    and properties: "\<forall>f. followsNature f \<longrightarrow> remains actual f"
  shows "\<not> (\<forall>d. ownFlesh d \<longrightarrow> punished d \<longrightarrow> \<not> remains d fever) \<and>
         (\<not> remains actual fever \<and> remains actual weight) \<and> actual \<noteq> retained"
proof -
  have reservation: "\<not> (\<forall>d. ownFlesh d \<longrightarrow> punished d \<longrightarrow> \<not> remains d fever)"
    using rising_in_ones_own_flesh_and_certainty_of_punishment_leave_a_former_bodily_defect_undetermined[where retained=retained and repaired=repaired and ownFlesh=ownFlesh and punished=punished and oldDefect="\<lambda>d. remains d fever", OF flesh sentence difference] by blast
  have verdict: "\<not> remains actual fever \<and> remains actual weight"
    using an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles[where fever=fever and weight=weight and weakened=weakened and followsNature=followsNature and remains="remains actual", OF examples restoration properties] by blast
  show ?thesis using reservation verdict difference by auto
qed

end
