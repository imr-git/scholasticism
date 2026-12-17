theory Integral_Parts_And_The_Three_Ends_Of_Penitential_Change
  imports The_Acts_Of_One_Sacrament_And_Their_Order_Toward_Reconciliation
begin

lemma predicating_sin_of_each_completed_mode_supports_a_species_division_only_for_the_subjects_of_that_predicate:
  fixes heart voice deed :: "'a"
    and entireFault entirePenance :: "'a \<Rightarrow> bool"
  assumes "entireFault heart \<and> entireFault voice \<and> entireFault deed"
    "\<forall> a. entireFault a \<longrightarrow> entirePenance a"
  shows "entirePenance heart \<and> entirePenance voice \<and> entirePenance deed"
  using assms by blast

lemma a_fault_can_be_complete_in_consent_while_another_course_has_speech_and_execution_as_distinct_constituents:
  fixes interior full :: "'a"
    and consent spoken executed guilty :: "'a \<Rightarrow> bool"
  assumes "consent interior \<and> \<not> spoken interior \<and> \<not> executed interior"
    "\<forall> a. consent a \<longrightarrow> guilty a"
    "consent full \<and> spoken full \<and> executed full"
  shows "(guilty interior \<and> \<not> executed interior) \<and> (guilty full \<and> spoken full \<and> executed full) \<and> interior \<noteq> full"
  using assms by blast

lemma containment_of_another_constituent_would_exclude_integrality_only_if_purpose_counted_as_actual_constitution:
  fixes intendsBoth containsActually integral :: "bool"
  assumes "intendsBoth"
    "intendsBoth \<longrightarrow> containsActually"
    "integral \<longrightarrow> \<not> containsActually"
  shows "\<not> integral"
  using assms by blast

lemma a_foundation_can_support_a_building_before_the_building_is_complete_as_contrition_can_intend_the_remaining_acts:
  fixes beginning ending :: "'t"
    and foundation finished purpose outward :: "'t \<Rightarrow> bool"
  assumes "foundation beginning \<and> \<not> finished beginning \<and> finished ending"
    "purpose beginning \<and> \<not> outward beginning"
  shows "(foundation beginning \<and> \<not> finished beginning) \<and> (purpose beginning \<and> \<not> outward beginning) \<and> beginning \<noteq> ending"
  using assms by blast

lemma the_analogy_to_simultaneous_segments_of_a_line_excludes_ordered_acts_only_if_every_integral_whole_has_that_geometry:
  fixes before afterStage :: "'t"
    and simultaneous :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and integral :: "bool"
  assumes "\<not> simultaneous before afterStage"
    "integral \<longrightarrow> simultaneous before afterStage"
  shows "\<not> integral"
  using assms by blast

lemma temporal_and_causal_order_can_link_actions_which_have_no_spatial_positions_of_their_own:
  fixes purpose confession :: "'a"
    and precedes supports locatedBefore :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "precedes purpose confession"
    "supports purpose confession"
    "\<not> locatedBefore purpose confession"
  shows "(precedes purpose confession \<and> supports purpose confession) \<and> \<not> (\<forall> x y. precedes x y \<longrightarrow> locatedBefore x y)"
  using assms by blast

lemma completion_requiring_all_three_acts_makes_a_recipient_with_only_the_inward_act_a_test_of_integrality:
  fixes person :: "'p"
    and heart voice satisfaction :: "'p \<Rightarrow> bool"
  assumes "heart person"
    "\<not> voice person"
  shows "heart person \<and> \<not> (heart person \<and> voice person \<and> satisfaction person)"
  by (rule no_single_integral_part_satisfies_the_conjunction_required_of_complete_penance[where contritionAlone=person and hasContrition=heart and hasConfession=voice and hasSatisfaction=satisfaction, OF assms(1,2)])

lemma the_absence_of_the_whole_power_and_of_the_whole_essence_from_one_constituent_excludes_both_rival_classifications:
  fixes confession :: "'a"
    and wholePower wholeEssence :: "'a \<Rightarrow> bool"
    and subjective potential integral :: "bool"
  assumes "\<not> wholePower confession \<and> \<not> wholeEssence confession"
    "subjective \<longrightarrow> (\<forall> a. wholePower a)"
    "potential \<longrightarrow> (\<forall> a. wholeEssence a)"
    "subjective \<or> potential \<or> integral"
  shows "\<not> subjective \<and> \<not> potential \<and> integral"
  using assms by blast

lemma the_second_plank_image_would_exclude_prebaptismal_penance_only_if_it_defined_every_act_of_the_virtue:
  fixes preparation :: "'a"
    and beforeBaptism afterBaptism penance :: "'a \<Rightarrow> bool"
  assumes "beforeBaptism preparation"
    "\<forall> a. beforeBaptism a \<longrightarrow> \<not> afterBaptism a"
    "\<forall> a. penance a \<longrightarrow> afterBaptism a"
  shows "\<not> penance preparation"
  using assms by blast

lemma the_act_preparing_for_baptism_and_the_remedy_after_shipwreck_have_different_relations_to_baptism:
  fixes rebuilding preparation :: "'a"
    and firstInRecovery priorToBaptism postbaptismal :: "'a \<Rightarrow> bool"
  assumes "firstInRecovery rebuilding \<and> postbaptismal rebuilding"
    "priorToBaptism preparation"
    "\<forall> a. postbaptismal a \<longrightarrow> \<not> priorToBaptism a"
  shows "(firstInRecovery rebuilding \<and> \<not> priorToBaptism rebuilding) \<and> \<not> postbaptismal preparation"
  by (rule being_first_in_rebuilding_and_being_a_disposition_before_baptism_assign_different_kinds_of_priority[where rebuilding=rebuilding and preparation=preparation and firstInRecovery=firstInRecovery and priorToBaptism=priorToBaptism and postbaptismal=postbaptismal, OF assms(1-3)])

lemma the_greater_remedy_covering_the_lighter_fault_entails_an_overlap_of_effects:
  fixes full :: "'r"
    and removesGrave removesLight :: "'r \<Rightarrow> bool"
  assumes "removesGrave full"
    "\<forall> r. removesGrave r \<longrightarrow> removesLight r"
  shows "\<exists> r. removesGrave r \<and> removesLight r"
  using assms by blast

lemma the_lesser_remedy_can_lack_the_greater_effect_even_when_the_greater_remedy_also_has_the_lesser_effect:
  fixes daily :: "'r"
    and clearsGrave clearsLight :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. clearsGrave r \<longrightarrow> clearsLight r"
    "clearsLight daily \<and> \<not> clearsGrave daily"
  shows "(\<forall> r. clearsGrave r \<longrightarrow> clearsLight r) \<and> \<not> (\<forall> r. clearsLight r \<longrightarrow> clearsGrave r)"
  using assms by blast

lemma the_presence_of_both_grave_and_lighter_faults_before_baptism_would_yield_two_aims_only_if_the_kind_of_fault_alone_fixed_the_division:
  fixes grave light :: "'f"
    and aim :: "'f \<Rightarrow> 'e"
  assumes "grave \<noteq> light"
    "\<forall> a b. aim a = aim b \<longrightarrow> a = b"
  shows "aim grave \<noteq> aim light"
  using assms by blast

lemma a_lighter_fault_before_baptism_needs_no_independent_rite_if_it_cannot_be_pardoned_while_the_associated_grave_obstacle_remains:
  fixes person :: "'p"
    and beforeLight grave grace pardoned :: "'p \<Rightarrow> bool"
  assumes "beforeLight person"
    "\<forall> p. beforeLight p \<longrightarrow> grave p"
    "\<forall> p. grave p \<longrightarrow> \<not> grace p"
    "\<forall> p. pardoned p \<longrightarrow> grace p"
  shows "grave person \<and> \<not> pardoned person"
proof -
  have g: "grave person" using assms(1,2) by blast
  have h: "\<not> pardoned person" by (rule an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault[where person=person and mortalFaultRemains=grave and hasGrace=grace and venialFaultRemitted=pardoned, OF g assms(3,4)])
  from g h show ?thesis by blast
qed

lemma the_three_practices_transmitted_from_augustine_include_preparation_before_baptism_reconciliation_after_grave_fault_and_daily_petition:
  fixes prior later daily :: "'c"
    and preBaptism postBaptism grave needsPenance needsBaptism needsReconciliation dailyFault prays :: "'c \<Rightarrow> bool"
  assumes "preBaptism prior"
    "postBaptism later"
    "grave later"
    "\<forall> x. preBaptism x \<longrightarrow> needsPenance x \<and> needsBaptism x"
    "\<forall> x. postBaptism x \<longrightarrow> grave x \<longrightarrow> needsPenance x \<and> needsReconciliation x"
    "dailyFault daily"
    "\<forall> x. dailyFault x \<longrightarrow> prays x"
  shows "(needsPenance prior \<and> needsBaptism prior) \<and> (needsPenance later \<and> needsReconciliation later) \<and> prays daily"
proof -
  note h = the_two_temporal_uses_of_penance_preserve_baptism_and_the_later_need_for_reconciliation[where prior=prior and later=later and preBaptism=preBaptism and postBaptism=postBaptism and grave=grave and requiresPenance=needsPenance and requiresBaptism=needsBaptism and requiresReconciliation=needsReconciliation, OF assms(1-5)]
  from h assms(6,7) show ?thesis by blast
qed

lemma regeneration_repair_of_a_corrupted_life_and_perfecting_an_existing_life_distinguish_three_penitential_acts_by_their_ends:
  fixes prior grave daily :: "'a"
    and aim :: "'a \<Rightarrow> 'e"
    and newLife repaired perfected :: "'e"
  assumes "aim prior = newLife"
    "aim grave = repaired"
    "aim daily = perfected"
    "newLife \<noteq> repaired \<and> newLife \<noteq> perfected \<and> repaired \<noteq> perfected"
  shows "prior \<noteq> grave \<and> prior \<noteq> daily \<and> grave \<noteq> daily"
proof -
  have pg: "prior \<noteq> grave" by (rule different_ends_can_distinguish_the_kinds_of_penitential_change[where beforeBaptism=prior and afterMortalFault=grave and intendedChange=aim and newLife=newLife and repairedLife=repaired, OF assms(1,2) conjunct1[OF assms(4)]])
  from pg assms show ?thesis by metis
qed

end
