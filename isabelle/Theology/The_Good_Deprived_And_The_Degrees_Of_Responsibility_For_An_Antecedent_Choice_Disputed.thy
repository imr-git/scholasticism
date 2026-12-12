theory The_Good_Deprived_And_The_Degrees_Of_Responsibility_For_An_Antecedent_Choice_Disputed
  imports The_Impaired_State_And_The_Antecedent_Knowledge_That_Changes_Attribution_Disputed
begin

lemma the_claim_that_a_fault_fosters_many_others_cannot_settle_its_gravity_by_object:
  fixes occasionsFaults gravestByObject :: "'a \<Rightarrow> bool"
    and intoxication :: "'a"
  assumes "occasionsFaults intoxication"
    "\<not> gravestByObject intoxication"
  shows "\<not> (\<forall> a. occasionsFaults a \<longrightarrow> gravestByObject a)"
  by (rule generating_further_faults_and_being_gravest_by_object_are_distinct[where gluttony=intoxication and occasionsOtherFaults=occasionsFaults and gravestByObject=gravestByObject, OF assms])

lemma removal_of_the_use_of_reason_yields_maximal_gravity_only_if_that_removal_exhausts_the_primary_comparison_of_goods:
  fixes removesRationalUse gravestByObject :: "'a \<Rightarrow> bool"
    and loss :: "'a"
  assumes "removesRationalUse loss"
    "\<forall> a. removesRationalUse a \<longrightarrow> gravestByObject a"
  shows "gravestByObject loss"
  using assms by blast

lemma the_objection_about_servitude_requires_the_narrated_curse_to_be_a_direct_penalty_for_the_drinking:
  fixes occasioned directlyPunished :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and drinking curse :: "'a"
  assumes "occasioned drinking curse"
    "\<not> directlyPunished drinking curse"
  shows "\<not> (\<forall> x y. occasioned x y \<longrightarrow> directlyPunished x y)"
  using assms by blast

lemma the_ordering_of_divine_good_above_created_goods_yields_a_counterexample_to_maximality_by_immediate_object:
  fixes deprivesHigher graverByObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and offenseAgainstGod drunkenness :: "'a"
  assumes "deprivesHigher offenseAgainstGod drunkenness"
    "\<forall> a b. deprivesHigher a b \<longrightarrow> graverByObject a b"
  shows "graverByObject offenseAgainstGod drunkenness"
  by (rule the_good_deprived_supplies_the_principle_of_comparison[where divineOffense=offenseAgainstGod and drunkenness=drunkenness and deprivesGreaterGood=deprivesHigher and graverByObject=graverByObject, OF assms])

lemma the_frequency_of_a_fault_and_its_gravity_can_rank_two_cases_oppositely: "\<exists>(frequency::bool \<Rightarrow> nat) (gravity::bool \<Rightarrow> nat). frequency False < frequency True \<and> gravity True < gravity False"
  by (rule exI[where x="\<lambda>x. if x then 5 else 1"], rule exI[where x="\<lambda>x. if x then 1 else 4"]) simp

lemma the_use_of_reason_can_have_a_bad_object_while_the_good_of_virtue_is_good_by_its_description:
  fixes exercisesReason disordered virtuous :: "'a \<Rightarrow> bool"
    and misuse :: "'a"
  assumes "exercisesReason misuse"
    "disordered misuse"
    "\<forall> a. disordered a \<longrightarrow> \<not> virtuous a"
  shows "\<not> (\<forall> a. exercisesReason a \<longrightarrow> virtuous a)"
  using assms by blast

lemma the_curse_in_genesis_nine_is_treated_as_mediated_by_another_act_in_aquinass_reply:
  fixes providesOccasion interpretedAsGround :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and drinking mockery curse :: "'a"
  assumes "providesOccasion drinking mockery"
    "interpretedAsGround mockery curse"
    "drinking \<noteq> mockery"
  shows "\<exists> middle. providesOccasion drinking middle \<and> interpretedAsGround middle curse \<and> drinking \<noteq> middle"
  using assms by blast

lemma two_counts_of_fault_need_not_imply_that_each_individual_fault_is_graver_than_it_would_otherwise_have_been: "\<exists>(prior::nat) later comparator. 0 < prior \<and> later < comparator \<and> comparator < prior + later"
  by (rule exI[where x=4], rule exI[where x=2], rule exI[where x=3]) simp

lemma classifying_an_antecedent_choice_as_faulty_is_compatible_with_reduced_control_in_a_later_act:
  fixes impaired culpablePrior :: "'a \<Rightarrow> bool"
    and unforeseen chosen :: "'a"
  assumes "impaired unforeseen \<and> impaired chosen"
    "\<not> culpablePrior unforeseen \<and> culpablePrior chosen"
  shows "(\<exists> a. impaired a \<and> \<not> culpablePrior a) \<and> (\<exists> a. impaired a \<and> culpablePrior a)"
  by (rule present_impairment_does_not_alone_settle_responsibility_for_its_consequences[where unforeseen=unforeseen and chosen=chosen and presentlyImpaired=impaired and antecedentlyCulpable=culpablePrior, OF assms])

lemma the_analogy_with_desire_requires_the_same_degree_of_interference_with_reason_in_both_cases:
  fixes hinders fullyDisables :: "'a \<Rightarrow> bool"
    and ordinaryDesire totalImpairment :: "'a"
  assumes "hinders ordinaryDesire \<and> \<not> fullyDisables ordinaryDesire"
    "hinders totalImpairment \<and> fullyDisables totalImpairment"
  shows "(\<exists> a. hinders a \<and> \<not> fullyDisables a) \<and> (\<exists> a. hinders a \<and> fullyDisables a)"
  using assms by blast

lemma augustines_reading_of_lot_supplies_a_conditional_case_for_the_earlier_rule_about_unwilled_total_loss_of_deliberation:
  fixes unwilled totalLoss whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "unwilled act"
    "totalLoss act"
    "\<forall> a. unwilled a \<longrightarrow> totalLoss a \<longrightarrow> whollyInvoluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable act"
  by (rule unwilled_total_loss_of_reason_excuses[where a=act and unwilled=unwilled and totalLoss=totalLoss and whollyInvoluntary=whollyInvoluntary and voluntary=voluntary and culpable=culpable, OF assms])

lemma an_aggregate_penalty_can_exceed_the_comparator_even_where_the_degree_assigned_to_the_later_act_is_less: "\<exists>(prior::nat) later comparator. 0 < prior \<and> later < comparator \<and> comparator < prior + later"
  by (rule two_counts_of_fault_need_not_imply_that_each_individual_fault_is_graver_than_it_would_otherwise_have_been)

lemma mitigation_in_respect_of_a_subsequent_impairment_need_not_be_mitigation_in_respect_of_the_prior_choice:
  fixes culpableOrigin mitigatedByImpairment :: "'a \<Rightarrow> bool"
    and earlier later :: "'a"
  assumes "culpableOrigin earlier"
    "mitigatedByImpairment later"
    "earlier \<noteq> later"
  shows "\<exists> x y. x \<noteq> y \<and> culpableOrigin x \<and> mitigatedByImpairment y"
  using assms by blast

lemma weakness_of_choice_and_the_deliberate_expression_of_a_settled_choice_can_have_different_moral_significance:
  fixes diminishesControl manifestsChoice mitigates showsIntensity :: "'a \<Rightarrow> bool"
    and prior consequent :: "'a"
  assumes "diminishesControl prior"
    "manifestsChoice consequent"
    "\<forall> a. diminishesControl a \<longrightarrow> mitigates a"
    "\<forall> a. manifestsChoice a \<longrightarrow> showsIntensity a"
  shows "mitigates prior \<and> showsIntensity consequent"
  by (rule the_order_of_passion_to_choice_changes_its_significance[where antecedent=prior and consequent=consequent and diminishesControl=diminishesControl and manifestsChoice=manifestsChoice and mitigates=mitigates and indicatesIntensity=showsIntensity, OF assms])

end
