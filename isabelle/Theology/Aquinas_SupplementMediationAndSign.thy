theory Aquinas_SupplementMediationAndSign
  imports Aquinas_SupplementEndAndOrigin
begin

lemma an_interval_between_cause_and_effect_refutes_causality_only_under_the_objections_unqualified_immediacy_rule:
  fixes causeTime effectTime :: "nat"
    and isCause :: "bool"
  assumes "causeTime < effectTime"
      "isCause \<longrightarrow> effectTime = causeTime"
  shows "\<not> isCause"
  using assms by auto

lemma an_alternative_route_to_an_effect_in_a_different_providential_order_refutes_the_necessity_of_one_route_across_all_orders:
  fixes alternative :: "'e"
    and effectOccurs usesThisCause :: "'e \<Rightarrow> bool"
  assumes "effectOccurs alternative \<and> \<not> usesThisCause alternative"
  shows "\<not> ((\<forall> w. effectOccurs w \<longrightarrow> usesThisCause w))"
  using assms by blast

lemma a_rule_making_christ_cause_of_every_resurrection_including_his_own_is_incompatible_with_the_denial_of_self_causation:
  fixes christ :: "'e"
    and rises :: "'e \<Rightarrow> bool"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rises christ"
      "\<not> causes christ christ"
  shows "\<not> ((\<forall> x. rises x \<longrightarrow> causes christ x))"
  using assms by blast

lemma absence_of_every_relevant_likeness_would_exclude_causality_if_causation_requires_a_relevant_likeness:
  fixes wicked christ :: "'e"
    and resembles derivesFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> resembles wicked christ"
      "(\<forall> x y. derivesFrom x y \<longrightarrow> resembles x y)"
  shows "\<not> derivesFrom wicked christ"
  using assms by blast

lemma first_fruits_entails_causal_priority_only_under_the_added_metaphysical_rule_for_the_first_in_an_order:
  fixes christ other :: "'e"
    and first :: "'e \<Rightarrow> bool"
    and posteriorTo causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "first christ \<and> posteriorTo other christ"
      "(\<forall> x y. first x \<longrightarrow> posteriorTo y x \<longrightarrow> causes x y)"
  shows "causes christ other"
  using assms by blast

lemma the_a_fortiori_move_from_justification_to_bodily_rising_needs_the_articles_factor_of_greater_affinity:
  fixes justification bodily :: "'e"
    and causedByRising :: "'e \<Rightarrow> bool"
    and affinity :: "'e \<Rightarrow> nat"
  assumes "causedByRising justification"
      "affinity justification \<le> affinity bodily"
      "(\<forall> x y. causedByRising x \<longrightarrow> affinity x \<le> affinity y \<longrightarrow> causedByRising y)"
  shows "causedByRising bodily"
  using assms by blast

lemma a_common_principal_cause_and_a_mediating_risen_exemplar_supply_different_relations_to_a_single_restoration:
  fixes divinity christ ourRising :: "'e"
    and produces actsThrough resembles :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "produces divinity christ"
      "actsThrough divinity christ \<and> produces christ ourRising"
      "(\<forall> x y. produces x y \<longrightarrow> x = christ \<longrightarrow> resembles y x)"
      "(\<forall> d i e. actsThrough d i \<longrightarrow> produces i e \<longrightarrow> produces d e)"
  shows "produces divinity ourRising \<and> resembles ourRising christ \<and> ((\<exists> i. produces divinity i \<and> produces i ourRising))"
  proof -
    have direct: "produces divinity ourRising" using assms(4)[rule_format, of divinity christ ourRising] assms(2) by blast
    have form: "resembles ourRising christ" using assms(3)[rule_format, of christ ourRising] assms(2) by blast
    have witness: "\<exists>i. produces divinity i \<and> produces i ourRising" using assms(1,2) by blast
    from direct form witness show ?thesis by blast
  qed

lemma an_immediate_beginning_and_a_later_appointed_completion_are_consistent_in_a_mediated_effect:
  fixes cause begins completion :: "nat"
  assumes "begins = cause"
      "begins < completion"
  shows "cause < completion \<and> begins = cause"
  using assms by arith

lemma actual_mediation_is_compatible_with_possible_direct_production_in_an_alternative_order:
  fixes actual alternative :: "'e"
    and hasEffect mediated :: "'e \<Rightarrow> bool"
  assumes "hasEffect actual \<and> mediated actual"
      "hasEffect alternative \<and> \<not> mediated alternative"
  shows "((\<exists> w. hasEffect w \<and> mediated w)) \<and> \<not> ((\<forall> w. hasEffect w \<longrightarrow> mediated w))"
  using assms by blast

lemma immediate_reception_by_one_member_and_mediated_reception_by_another_do_not_imply_two_species:
  fixes head member :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and immediate :: "'e \<Rightarrow> bool"
  assumes "kind head = kind member"
      "immediate head \<and> \<not> immediate member"
  shows "kind head = kind member \<and> \<not> ((\<forall> x y. kind x = kind y \<longrightarrow> (immediate x \<longleftrightarrow> immediate y)))"
  using assms by blast

lemma shared_immortal_life_suffices_for_the_claim_of_some_likeness_even_where_likeness_in_glory_is_absent:
  fixes christ wicked :: "'e"
    and immortal glory :: "'e \<Rightarrow> bool"
  assumes "immortal christ \<and> immortal wicked"
      "glory christ \<and> \<not> glory wicked"
  shows "(immortal christ \<and> immortal wicked) \<and> \<not> (glory christ \<longleftrightarrow> glory wicked)"
  using assms by blast

lemma sufficiency_of_the_principal_agent_excludes_a_secondary_sign_only_if_secondary_agency_is_incompatible_with_that_sufficiency:
  fixes sufficient instrument :: "bool"
  assumes "sufficient"
      "sufficient \<longrightarrow> \<not> instrument"
  shows "\<not> instrument"
  using assms by blast

lemma an_inaudible_subject_rules_out_a_signal_whose_entire_effect_requires_prior_hearing:
  fixes deceased :: "'e"
    and hears responds :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. responds x \<longrightarrow> hears x)"
      "\<not> hears deceased"
  shows "\<not> responds deceased"
  using assms by blast

lemma a_miraculously_bestowed_habit_can_have_natural_operations_without_every_instrumental_act_becoming_natural:
  fixes seeing voice :: "'e"
    and receivedPower naturalAct :: "'e \<Rightarrow> bool"
  assumes "receivedPower seeing \<and> naturalAct seeing"
      "receivedPower voice \<and> \<not> naturalAct voice"
  shows "((\<exists> x. receivedPower x \<and> naturalAct x)) \<and> \<not> ((\<forall> x. receivedPower x \<longrightarrow> naturalAct x))"
  using assms by blast

lemma the_pauline_trumpet_is_linked_to_resurrection_in_the_scene_without_specifying_the_physics_of_the_sign:
  fixes advent :: "'e"
    and trumpet rising :: "'e \<Rightarrow> bool"
  assumes "trumpet advent \<and> rising advent"
  shows "(\<exists> t. trumpet t \<and> rising t)"
  using assms by blast

lemma the_name_trumpet_can_refer_to_the_sons_vivifying_voice_under_lombards_identification:
  fixes trumpet voice :: "'e"
    and vivifies :: "'e \<Rightarrow> bool"
  assumes "vivifies voice"
      "voice = trumpet"
  shows "vivifies trumpet"
  using assms by simp

lemma either_an_audible_command_or_a_manifest_appearance_can_meet_the_requirement_for_a_public_bodily_sign_of_the_cause:
  fixes sign :: "'e"
    and audible manifest commands bodilySign :: "'e \<Rightarrow> bool"
  assumes "audible sign \<or> manifest sign"
      "(\<forall> x. audible x \<longrightarrow> commands x \<and> bodilySign x)"
      "(\<forall> x. manifest x \<longrightarrow> commands x \<and> bodilySign x)"
  shows "commands sign \<and> bodilySign sign"
  using assms by blast

lemma a_sign_communicating_a_will_can_be_an_instrument_of_execution_without_becoming_the_principal_power:
  fixes sign agent :: "'e"
    and communicates executes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and willing :: "'e \<Rightarrow> bool"
  assumes "willing agent"
      "communicates sign agent"
      "(\<forall> s p. willing p \<longrightarrow> communicates s p \<longrightarrow> executes p s)"
  shows "executes agent sign \<and> communicates sign agent"
  using assms by blast

lemma an_apprehension_that_follows_awakening_cannot_be_the_prior_cause_of_that_same_awakening:
  fixes sound awakening awareness :: "nat"
  assumes "sound \<le> awakening \<and> awakening < awareness"
  shows "\<not> awareness \<le> awakening \<and> sound < awareness"
  using assms by arith

lemma a_derivative_instrumental_capacity_does_not_meet_the_condition_for_a_new_standalone_natural_principle:
  fixes voice :: "'e"
    and completeNaturalPower derivative :: "'e \<Rightarrow> bool"
  assumes "derivative voice"
      "(\<forall> x. derivative x \<longrightarrow> \<not> completeNaturalPower x)"
  shows "\<not> completeNaturalPower voice"
  using assms by blast

lemma the_analogy_with_creation_excludes_an_angelic_act_of_infusing_the_soul_without_excluding_preparation_of_the_body:
  fixes soulAction preparation :: "'e"
    and angelic :: "'e \<Rightarrow> bool"
  assumes "\<not> angelic soulAction"
      "angelic preparation"
  shows "soulAction \<noteq> preparation \<and> \<not> ((\<forall> x. \<not> angelic x))"
  using assms by auto

lemma assigning_miracles_to_one_angelic_order_would_exclude_another_order_only_if_the_commission_were_entirely_exclusive:
  fixes archangel virtues :: "'e"
    and serves :: "'e \<Rightarrow> bool"
  assumes "archangel \<noteq> virtues"
      "(\<forall> x. serves x \<longrightarrow> x = virtues)"
  shows "\<not> serves archangel"
  using assms by blast

lemma the_pauline_archangels_voice_supplies_an_instance_of_an_angelic_function_at_the_descent:
  fixes archangel :: "'e"
    and announces :: "'e \<Rightarrow> bool"
  assumes "announces archangel"
  shows "(\<exists> x. announces x)"
  using assms by blast

lemma preparing_the_materials_is_a_ministerial_task_while_the_reunion_and_glorification_are_reserved_to_the_principal_agent:
  fixes gather prepare reunite glorify :: "'e"
    and physicalPreparation immediateDivine angelic :: "'e \<Rightarrow> bool"
  assumes "physicalPreparation gather \<and> physicalPreparation prepare"
      "immediateDivine reunite \<and> immediateDivine glorify"
      "(\<forall> x. physicalPreparation x \<longrightarrow> angelic x)"
      "(\<forall> x. immediateDivine x \<longrightarrow> \<not> angelic x)"
  shows "(angelic gather \<and> angelic prepare) \<and> (\<not> angelic reunite \<and> \<not> angelic glorify)"
  using assms by blast

lemma one_principal_minister_and_several_cooperators_can_share_an_assignment_without_each_being_its_principal:
  fixes michael guardian :: "'e"
    and chief cooperates serves :: "'e \<Rightarrow> bool"
  assumes "chief michael"
      "cooperates guardian \<and> \<not> chief guardian"
      "(\<forall> x. chief x \<longrightarrow> serves x)"
      "(\<forall> x. cooperates x \<longrightarrow> serves x)"
  shows "(serves michael \<and> serves guardian) \<and> \<not> ((\<forall> x. serves x \<longrightarrow> chief x))"
  using assms by blast

end
