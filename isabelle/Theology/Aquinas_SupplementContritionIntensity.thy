theory Aquinas_SupplementContritionIntensity
  imports Aquinas_SupplementContritionSpecification
begin

lemma felt_bodily_injury_can_outrank_sin_on_the_scale_of_exterior_sensation:
  fixes wound sin :: "'e"
    and feltInjury pain :: "'e \<Rightarrow> nat"
  assumes "feltInjury sin < feltInjury wound"
      "(\<forall> x y. feltInjury x < feltInjury y \<longrightarrow> pain x < pain y)"
  shows "pain sin < pain wound"
  using assms by blast

lemma ranking_tears_as_a_measure_of_all_sorrow_would_make_bereavement_outrank_tearless_contrition:
  fixes penitence bereavement :: "'e"
    and tears sorrow :: "'e \<Rightarrow> nat"
  assumes "tears penitence < tears bereavement"
      "(\<forall> x y. tears x < tears y \<longrightarrow> sorrow x < sorrow y)"
  shows "sorrow penitence < sorrow bereavement"
  using assms by blast

lemma an_argument_from_mixed_joy_requires_the_joy_to_be_contrary_to_the_sorrow_itself:
  fixes repentance :: "'e"
    and includesJoy contraryJoy reducesSorrow :: "'e \<Rightarrow> bool"
  assumes "includesJoy repentance"
      "(\<forall> x. includesJoy x \<longrightarrow> contraryJoy x)"
      "(\<forall> x. contraryJoy x \<longrightarrow> reducesSorrow x)"
  shows "reducesSorrow repentance"
  using assms by blast

lemma the_proposed_test_of_maximal_displeasure_requires_a_preference_for_every_punishment_over_sin:
  fixes penitent :: "'e"
    and ranksFaultWorst prefersEveryPain :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. ranksFaultWorst x \<longrightarrow> prefersEveryPain x)"
      "\<not> prefersEveryPain penitent"
  shows "\<not> ranksFaultWorst penitent"
  using assms by blast

lemma a_sorrow_rooted_in_the_greatest_love_is_greatest_under_the_proposed_ordering:
  fixes charity :: "'e"
    and loveDegree sorrowAtOpposite :: "'e \<Rightarrow> nat"
  assumes "(\<forall> x. loveDegree x \<le> loveDegree charity)"
      "(\<forall> x y. loveDegree x \<le> loveDegree y \<longrightarrow> sorrowAtOpposite x \<le> sorrowAtOpposite y)"
  shows "(\<forall> x. sorrowAtOpposite x \<le> sorrowAtOpposite charity)"
  using assms by blast

lemma rational_sorrow_is_greater_for_the_greater_evil_under_the_given_measure:
  fixes fault penalty :: "'e"
    and evilDegree dueSorrow :: "'e \<Rightarrow> nat"
  assumes "evilDegree penalty < evilDegree fault"
      "(\<forall> x y. evilDegree x < evilDegree y \<longrightarrow> dueSorrow x < dueSorrow y)"
  shows "dueSorrow penalty < dueSorrow fault"
  using assms by blast

lemma external_unawareness_of_an_injury_is_compatible_with_rational_recognition:
  fixes fault :: "'e"
    and externallySensed rationallyJudged :: "'e \<Rightarrow> bool"
  assumes "\<not> externallySensed fault"
      "rationallyJudged fault"
  shows "\<not> ((\<forall> x. rationallyJudged x \<longrightarrow> externallySensed x))"
  using assms by blast

lemma a_bodily_sign_tracks_sensitive_affection_more_immediately_than_rational_displeasure:
  fixes spiritual sensible :: "'e"
    and immediacy tears :: "'e \<Rightarrow> nat"
  assumes "immediacy spiritual < immediacy sensible"
      "(\<forall> x y. immediacy x < immediacy y \<longrightarrow> tears x < tears y)"
  shows "tears spiritual < tears sensible"
  using assms by blast

lemma joy_at_the_rightful_act_is_distinct_from_approval_of_its_sinful_object:
  fixes act fault :: "'e"
    and delightsIn rejects :: "'e \<Rightarrow> bool"
  assumes "delightsIn act"
      "rejects fault"
      "(\<forall> x. rejects x \<longrightarrow> \<not> delightsIn x)"
  shows "delightsIn act \<and> \<not> delightsIn fault"
  using assms by blast

lemma offense_against_god_loss_of_union_and_indirect_self_harm_form_an_order_of_displeasure:
  fixes indirectHarm separation divineOffense :: "nat"
  assumes "indirectHarm < separation"
      "separation < divineOffense"
  shows "indirectHarm < divineOffense"
  using assms by auto

lemma the_argument_from_extreme_ascetical_language_requires_an_unqualified_practical_endorsement:
  fixes extremeGrief :: "'e"
    and takenAsPraiseworthy excessive :: "'e \<Rightarrow> bool"
  assumes "takenAsPraiseworthy extremeGrief"
      "(\<forall> x. takenAsPraiseworthy x \<longrightarrow> \<not> excessive x)"
  shows "\<not> excessive extremeGrief"
  using assms by blast

lemma unrestricted_charity_is_relevant_to_the_sorrow_that_shares_its_formal_measure:
  fixes rationalSorrow :: "'e"
    and proportionedToCharity excessiveUnderThisAspect :: "'e \<Rightarrow> bool"
  assumes "proportionedToCharity rationalSorrow"
      "(\<forall> x. proportionedToCharity x \<longrightarrow> \<not> excessiveUnderThisAspect x)"
  shows "\<not> excessiveUnderThisAspect rationalSorrow"
  using assms by blast

lemma a_sensitive_affection_can_exceed_the_measure_of_a_moral_virtue:
  fixes actualIntensity fittingLimit :: "nat"
  assumes "fittingLimit < actualIntensity"
  shows "\<not> actualIntensity \<le> fittingLimit"
  using assms by auto

lemma acknowledging_a_desert_does_not_amount_to_willing_its_physical_execution:
  fixes penalty :: "'e"
    and acknowledgesDesert willsExecution :: "'e \<Rightarrow> bool"
  assumes "acknowledgesDesert penalty"
      "\<not> willsExecution penalty"
  shows "\<not> ((\<forall> x. acknowledgesDesert x \<longrightarrow> willsExecution x))"
  using assms by blast

lemma the_assessment_of_excess_is_indexed_to_the_power_in_which_the_sorrow_occurs:
  fixes reason sense :: "'e"
    and canBeExcessive :: "'e \<Rightarrow> bool"
  assumes "\<not> canBeExcessive reason"
      "canBeExcessive sense"
  shows "reason \<noteq> sense"
  using assms by metis

lemma paulas_praise_would_imply_equal_sorrow_only_if_the_comparator_were_her_own_grief_for_grave_faults:
  fixes herLesser comparisonGrief herGraver :: "nat"
  assumes "herLesser = comparisonGrief"
      "comparisonGrief = herGraver"
  shows "herLesser = herGraver"
  using assms by simp

lemma one_single_intensity_cannot_be_unequal_to_itself_at_the_same_instant:
  fixes act :: "'e"
    and overallIntensity :: "'e \<Rightarrow> nat"
    and low high :: "nat"
  assumes "overallIntensity act = low"
      "overallIntensity act = high"
  shows "low = high"
  using assms by simp

lemma equal_aversion_would_determine_equal_sorrow_if_it_were_the_only_relevant_input:
  fixes first second :: "'e"
    and turnsAway :: "'e \<Rightarrow> 'f"
    and sorrowByAversion :: "'f \<Rightarrow> nat"
  assumes "turnsAway first = turnsAway second"
  shows "sorrowByAversion (turnsAway first) = sorrowByAversion (turnsAway second)"
  using assms by simp

lemma differentiated_satisfaction_provides_a_measure_for_differentiated_penitential_sorrow:
  fixes first second :: "'e"
    and owedSatisfaction chosenSorrow :: "'e \<Rightarrow> nat"
  assumes "owedSatisfaction first < owedSatisfaction second"
      "(\<forall> x y. owedSatisfaction x < owedSatisfaction y \<longrightarrow> chosenSorrow x < chosenSorrow y)"
  shows "chosenSorrow first < chosenSorrow second"
  using assms by blast

lemma a_stronger_reason_to_avoid_a_fault_gives_a_stronger_reason_for_regret_under_the_proposed_correspondence:
  fixes lesser greater :: "'e"
    and reasonToAvoid reasonForRegret :: "'e \<Rightarrow> nat"
  assumes "reasonToAvoid lesser < reasonToAvoid greater"
      "(\<forall> x y. reasonToAvoid x < reasonToAvoid y \<longrightarrow> reasonForRegret x < reasonForRegret y)"
  shows "reasonForRegret lesser < reasonForRegret greater"
  using assms by blast

lemma paulas_sorrow_for_lesser_faults_can_match_others_sorrow_for_grave_faults_without_flattening_her_own_scale:
  fixes herLesser othersGraver herGraver :: "nat"
  assumes "herLesser = othersGraver"
      "herLesser < herGraver"
  shows "othersGraver < herGraver"
  using assms by simp

lemma one_general_act_can_include_different_relations_to_two_faults:
  fixes act :: "'e"
    and lesser greater :: "'f"
    and implicitWeight :: "'e \<Rightarrow> 'f \<Rightarrow> nat"
  assumes "implicitWeight act lesser < implicitWeight act greater"
  shows "lesser \<noteq> greater"
  using assms by auto

lemma an_equal_loss_of_grace_is_compatible_with_unequal_disorder:
  fixes first second :: "'e"
    and losesGrace :: "'e \<Rightarrow> bool"
    and disorder :: "'e \<Rightarrow> nat"
  assumes "losesGrace first"
      "losesGrace second"
      "disorder first < disorder second"
  shows "(losesGrace first \<and> losesGrace second) \<and> disorder first \<noteq> disorder second"
  using assms by auto

end
