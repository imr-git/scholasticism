theory The_First_Movement_And_The_Condemnation_Named_In_Romans
  imports One_Intellectual_Faculty_And_Different_Modes_Of_Knowing
begin

lemma pauls_release_from_condemnation_for_those_in_christ_reaches_each_first_movement_of_another_person_only_with_a_converse_and_an_attribution_rule:
  fixes person :: "'p"
    and inChrist spared movementMortallyImputed :: "'p \<Rightarrow> bool"
  assumes "\<not> inChrist person"
    "\<forall> p. spared p \<longrightarrow> inChrist p"
    "\<forall> p. \<not> spared p \<longrightarrow> movementMortallyImputed p"
  shows "\<not> spared person \<and> movementMortallyImputed person"
  using assms by blast

lemma the_same_remaining_impulse_in_two_persons_can_have_different_significance_for_an_inherited_debt_without_establishing_new_mortal_consent:
  fixes renewed unrenewed :: "'p"
    and feels debt newConsent :: "'p \<Rightarrow> bool"
  assumes "feels renewed \<and> feels unrenewed"
    "\<not> debt renewed"
    "debt unrenewed"
    "\<not> newConsent unrenewed"
  shows "(feels renewed \<and> \<not> debt renewed) \<and> (feels unrenewed \<and> debt unrenewed \<and> \<not> newConsent unrenewed) \<and> \<not> (\<forall> p. feels p \<longrightarrow> debt p)"
  using assms by blast

lemma anselms_assertion_of_condemnation_without_consent_requires_an_additional_identification_to_convict_the_particular_movement_as_a_new_mortal_fault:
  fixes person :: "'p"
    and feels consents liable newlyMortal :: "'p \<Rightarrow> bool"
  assumes "feels person \<and> \<not> consents person"
    "liable person"
    "\<forall> p. feels p \<longrightarrow> liable p \<longrightarrow> newlyMortal p"
  shows "(liable person \<and> \<not> consents person) \<and> newlyMortal person"
  using assms by blast

lemma an_original_requirement_to_be_free_of_disordered_movement_implies_a_new_actual_fault_only_if_its_violation_is_an_actual_choice:
  fixes person :: "'p"
    and fallsShort newlyCulpable :: "'p \<Rightarrow> bool"
  assumes "fallsShort person"
    "\<forall> p. fallsShort p \<longrightarrow> newlyCulpable p"
  shows "newlyCulpable person"
  using assms by blast

lemma a_defect_relative_to_original_justice_can_be_present_without_a_newly_imputable_choice:
  fixes person :: "'p"
    and lacksOriginal consent actualFault :: "'p \<Rightarrow> bool"
  assumes "lacksOriginal person"
    "\<not> consent person"
    "\<forall> p. actualFault p \<longrightarrow> consent p"
  shows "(lacksOriginal person \<and> \<not> actualFault person) \<and> \<not> (\<forall> p. lacksOriginal p \<longrightarrow> actualFault p)"
  using assms by blast

lemma the_impartiality_appealed_to_in_acts_applies_to_the_same_kind_of_unconsented_movement_in_both_cases:
  fixes first second :: "'p"
    and sameCase :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and charged :: "'p \<Rightarrow> bool"
  assumes "sameCase first second"
    "\<forall> p q. sameCase p q \<longrightarrow> (charged p \<longleftrightarrow> charged q)"
    "\<not> charged first"
  shows "\<not> charged second"
  using assms by blast

lemma the_lack_of_consent_excludes_mortal_imputation_to_a_first_sensory_movement_in_both_a_believer_and_an_unbeliever:
  fixes believer unbeliever :: "'p"
    and unbelieving assents mortal :: "'p \<Rightarrow> bool"
  assumes "unbelieving unbeliever \<and> \<not> unbelieving believer"
    "\<not> assents unbeliever \<and> \<not> assents believer"
    "\<forall> p. mortal p \<longrightarrow> assents p"
  shows "(unbelieving unbeliever \<and> \<not> mortal unbeliever) \<and> (\<not> unbelieving believer \<and> \<not> mortal believer) \<and> \<not> (\<forall> p. unbelieving p \<longrightarrow> mortal p)"
proof -
 have u: "unbelieving unbeliever" and m: "\<not> assents unbeliever" using assms(1,2) by auto
 note h = absence_of_faith_does_not_supply_missing_deliberate_consent[where unbelieving=unbelieving and consent=assents and mortal=mortal and movement=unbeliever, OF u m assms(3)]
 have second: "\<not> mortal believer" using assms(2,3) by blast
 from h second assms(1) show ?thesis by blast
qed

end
