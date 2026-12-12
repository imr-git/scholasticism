theory Aquinas_SupplementPrerequisitesForOrdination
  imports Aquinas_SupplementGraceAndTheDegreesOfOrder
begin

lemma divine_active_power_without_reception_defeats_only_an_unrestricted_dependency_of_every_active_power:
  fixes god :: "'e"
    and hasActivePower hasReceptivePower :: "'e \<Rightarrow> bool"
  assumes "hasActivePower god \<and> \<not> hasReceptivePower god"
  shows "\<not> ((\<forall> x. hasActivePower x \<longrightarrow> hasReceptivePower x))"
  using assms by blast

lemma under_the_baptismal_prerequisite_a_reasonable_false_belief_does_not_supply_actual_ordination:
  fixes presumedPriest :: "'e"
    and reasonablyBelievesBaptized baptized actuallyOrdained :: "'e \<Rightarrow> bool"
  assumes "reasonablyBelievesBaptized presumedPriest \<and> \<not> baptized presumedPriest"
      "(\<forall> x. actuallyOrdained x \<longrightarrow> baptized x)"
  shows "reasonablyBelievesBaptized presumedPriest \<and> \<not> actuallyOrdained presumedPriest"
  using assms by blast

lemma the_gateway_role_of_baptism_applies_to_orders_as_one_of_the_other_sacraments:
  fixes person :: "'e"
    and orders :: "'f"
    and otherSacrament :: "'f \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and baptized :: "'e \<Rightarrow> bool"
  assumes "otherSacrament orders"
      "(\<forall> x r. otherSacrament r \<longrightarrow> receives x r \<longrightarrow> baptized x)"
      "receives person orders"
  shows "baptized person"
  using assms by blast

lemma a_derived_active_power_presupposes_a_capacity_to_receive_it_without_imposing_that_requirement_on_self_possessed_power:
  fixes person god :: "'e"
    and activeFromAnother receptiveForPower active :: "'e \<Rightarrow> bool"
  assumes "activeFromAnother person"
      "(\<forall> x. activeFromAnother x \<longrightarrow> receptiveForPower x)"
      "active god \<and> \<not> receptiveForPower god"
  shows "receptiveForPower person \<and> \<not> ((\<forall> x. active x \<longrightarrow> receptiveForPower x))"
  using assms by blast

lemma a_missing_ordination_can_propagate_through_an_attempted_episcopal_conferral:
  fixes supposedBishop candidate :: "'e"
    and baptized hasOrders :: "'e \<Rightarrow> bool"
    and validlyOrdains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> baptized supposedBishop"
      "(\<forall> x. hasOrders x \<longrightarrow> baptized x)"
      "(\<forall> x y. validlyOrdains x y \<longrightarrow> hasOrders x)"
  shows "\<not> hasOrders supposedBishop \<and> \<not> validlyOrdains supposedBishop candidate"
  using assms by blast

lemma confirmation_is_required_for_orders_if_the_three_characters_form_one_unbroken_chain_of_receptive_prerequisites:
  fixes ordinand :: "'e"
    and ordered confirmed baptized :: "'e \<Rightarrow> bool"
  assumes "ordered ordinand"
      "(\<forall> x. ordered x \<longrightarrow> confirmed x)"
      "(\<forall> x. confirmed x \<longrightarrow> baptized x)"
  shows "confirmed ordinand \<and> baptized ordinand"
  using assms by blast

lemma the_fitting_strength_of_one_who_strengthens_others_supports_confirmation_as_preparation:
  fixes minister :: "'e"
    and strengthensOthers shouldBeStrengthened fittinglyConfirmed :: "'e \<Rightarrow> bool"
  assumes "strengthensOthers minister"
      "(\<forall> x. strengthensOthers x \<longrightarrow> shouldBeStrengthened x)"
      "(\<forall> x. shouldBeStrengthened x \<longrightarrow> fittinglyConfirmed x)"
  shows "fittinglyConfirmed minister"
  using assms by blast

lemma a_power_received_before_confirmation_rules_out_confirmation_as_its_universal_prerequisite:
  fixes beforeAscension afterAscension :: "nat"
    and hasOrderAt confirmedAt :: "nat \<Rightarrow> bool"
  assumes "beforeAscension < afterAscension"
      "hasOrderAt beforeAscension"
      "(\<forall> t. confirmedAt t \<longrightarrow> afterAscension \<le> t)"
  shows "\<not> ((\<forall> t. hasOrderAt t \<longrightarrow> confirmedAt t))"
  using assms by (metis not_less)

lemma baptismal_receptivity_can_ground_two_sacraments_without_confirmation_grounding_reception_of_orders:
  fixes candidate :: "'e"
    and baptized confirmed receivesOrders :: "'e \<Rightarrow> bool"
  assumes "receivesOrders candidate \<and> \<not> confirmed candidate"
      "(\<forall> x. receivesOrders x \<longrightarrow> baptized x)"
  shows "baptized candidate \<and> \<not> ((\<forall> x. receivesOrders x \<longrightarrow> confirmed x))"
  using assms confirmation_may_be_fitting_without_being_necessary_for_validity by metis

lemma a_fitting_preparation_can_be_absent_from_an_otherwise_valid_candidate:
  fixes candidate :: "'e"
    and receivesOrders confirmed fittingPreparation :: "'e \<Rightarrow> bool"
  assumes "receivesOrders candidate \<and> \<not> confirmed candidate"
      "(\<forall> x. receivesOrders x \<longrightarrow> fittingPreparation x)"
  shows "fittingPreparation candidate \<and> \<not> confirmed candidate"
  using assms by blast

lemma greater_similarity_between_orders_yields_an_antecedent_condition_only_if_receptivity_tracks_kind_similarity:
  fixes baptism lower higher :: "'e"
    and closerFor :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
    and prerequisites :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "closerFor lower baptism higher"
      "prerequisites baptism higher"
      "(\<forall> x y r. closerFor x y r \<longrightarrow> prerequisites y r \<longrightarrow> prerequisites x r)"
  shows "prerequisites lower higher"
  using assms by blast

lemma a_higher_grade_requires_all_prior_grades_if_the_grades_are_successive_stages_of_one_motion:
  fixes lower higher :: "'e"
    and beforeInOneMotion :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and received :: "'e \<Rightarrow> bool"
  assumes "beforeInOneMotion lower higher"
      "(\<forall> x y. beforeInOneMotion x y \<longrightarrow> received y \<longrightarrow> received x)"
      "received higher"
  shows "received lower"
  using assms by blast

lemma the_practice_of_supplying_a_missing_lower_order_without_reordination_rules_out_its_necessity_for_the_higher:
  fixes missingLower :: "'e"
    and essentialToHigher requiresReordination :: "'e \<Rightarrow> bool"
  assumes "\<not> requiresReordination missingLower"
      "(\<forall> x. essentialToHigher x \<longrightarrow> requiresReordination x)"
  shows "\<not> essentialToHigher missingLower"
  using assms by blast

lemma the_baptismal_capacity_to_receive_orders_is_a_different_relation_from_resemblance_between_two_orders:
  fixes baptism lower higher :: "'e"
    and similar enablesReception :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "similar lower higher"
      "enablesReception baptism higher \<and> \<not> enablesReception lower higher"
  shows "enablesReception baptism higher \<and> \<not> ((\<forall> x y. similar x y \<longrightarrow> enablesReception x y))"
  using assms by blast

lemma grades_of_different_beings_do_not_require_a_history_of_passing_through_each_lower_kind:
  fixes angel :: "'e"
    and humanKind angelKind :: "'f"
    and higherThan :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and wasOfKind :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "higherThan angelKind humanKind"
      "wasOfKind angel angelKind"
      "\<not> wasOfKind angel humanKind"
  shows "\<not> ((\<forall> x u v. higherThan u v \<longrightarrow> wasOfKind x u \<longrightarrow> wasOfKind x v))"
  using assms by blast

end
