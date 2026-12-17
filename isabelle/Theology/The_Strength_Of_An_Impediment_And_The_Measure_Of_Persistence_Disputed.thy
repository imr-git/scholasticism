theory The_Strength_Of_An_Impediment_And_The_Measure_Of_Persistence_Disputed
  imports External_Impediments_The_Mutable_Will_And_The_Gift_Of_Perseverance_Disputed
begin

lemma the_glosss_sexual_sense_of_molles_in_first_corinthians_does_not_by_itself_determine_the_scope_of_the_ethical_term:
  fixes underEthicalTerm underGloss opposesPerseverance :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underEthicalTerm act"
    "\<forall> a. underEthicalTerm a \<longrightarrow> underGloss a"
    "\<forall> a. underGloss a \<longrightarrow> \<not> opposesPerseverance a"
  shows "\<not> opposesPerseverance act"
  using assms by blast

lemma classifying_delicacy_under_intemperance_would_remove_the_role_of_perseverance_only_under_an_exclusive_classification:
  fixes sensitiveToPleasure avoidsEffort :: "'a \<Rightarrow> bool"
    and difficultCase :: "'a"
  assumes "sensitiveToPleasure difficultCase"
    "avoidsEffort difficultCase"
  shows "\<not> (\<forall> a. sensitiveToPleasure a \<longrightarrow> \<not> avoidsEffort a)"
  using assms by blast

lemma an_excess_in_play_can_be_opposed_to_ready_wit_while_the_desire_for_rest_is_a_further_consideration:
  fixes excessivePlay concernsWit concernsPersistence :: "'a \<Rightarrow> bool"
    and pastime :: "'a"
  assumes "excessivePlay pastime"
    "\<forall> a. excessivePlay a \<longrightarrow> concernsWit a"
    "\<forall> a. concernsWit a \<longrightarrow> \<not> concernsPersistence a"
  shows "\<not> concernsPersistence pastime"
  using assms by blast

lemma aristotles_opposition_to_perseverance_requires_attention_to_the_strength_of_what_overcame_the_agent:
  fixes yields weakImpediment excessiveYielding :: "'a \<Rightarrow> bool"
    and severe :: "'a"
  assumes "yields severe"
    "\<not> weakImpediment severe"
    "\<forall> a. excessiveYielding a \<longrightarrow> weakImpediment a"
  shows "\<not> (\<forall> a. yields a \<longrightarrow> excessiveYielding a)"
  by (rule yielding_under_overwhelming_pressure_does_not_establish_excessive_softness[where caseOfDuress=severe and yields=yields and weakPressure=weakImpediment and defectOfSoftness=excessiveYielding]) (use assms in auto)+

lemma a_habituation_explanation_of_sensitivity_to_lost_pleasure_leaves_a_distinct_constitutional_explanation_undetermined:
  fixes accustomedToPleasure findsItsAbsenceHard constitutionalCause :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "accustomedToPleasure person"
    "\<forall> p. accustomedToPleasure p \<longrightarrow> findsItsAbsenceHard p"
    "\<not> constitutionalCause person"
  shows "\<exists> p. findsItsAbsenceHard p \<and> \<not> constitutionalCause p"
  using assms by blast

lemma the_toils_that_reduce_an_enjoyment_can_be_distinguished_from_the_absence_of_enjoyment_that_results:
  fixes diminishes :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and grievesAtAbsence :: "'g \<Rightarrow> bool"
    and findsBurdensome :: "'a \<Rightarrow> bool"
    and labor :: "'a"
    and pleasure :: "'g"
  assumes "diminishes labor pleasure"
    "grievesAtAbsence pleasure"
    "\<forall> a g. diminishes a g \<longrightarrow> grievesAtAbsence g \<longrightarrow> findsBurdensome a"
  shows "findsBurdensome labor"
  using assms by blast

lemma the_pleasure_of_play_and_its_rest_from_labor_can_be_considered_separately_in_one_choice:
  fixes excessivePleasure excessiveRest concernsWit concernsPersistence :: "'a \<Rightarrow> bool"
    and pastime :: "'a"
  assumes "excessivePleasure pastime"
    "excessiveRest pastime"
    "\<forall> a. excessivePleasure a \<longrightarrow> concernsWit a"
    "\<forall> a. excessiveRest a \<longrightarrow> concernsPersistence a"
  shows "concernsWit pastime \<and> concernsPersistence pastime"
  using assms by blast

lemma gregorys_classification_of_obstinacy_under_vainglory_can_be_recovered_from_the_seven_modes_of_self_display:
  "\<exists>m. daughter_at m = Vainglory_Obstinacy"
proof -
  from gregorys_seven_daughters_are_classified_by_three_forms_of_direct_display_and_four_forms_of_refusal_to_yield
  have all_names: "\<forall>d::vainglory_daughter. \<exists>m. daughter_at m = d" by (rule conjunct1)
  from all_names[THEN spec, of Vainglory_Obstinacy] show ?thesis .
qed

lemma yielding_to_pleasure_in_winning_does_not_preclude_an_excess_of_adherence_to_ones_own_judgment:
  fixes yieldsToPleasure insistsExcessively :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "yieldsToPleasure dispute"
    "insistsExcessively dispute"
  shows "\<not> (\<forall> a. yieldsToPleasure a \<longrightarrow> \<not> insistsExcessively a)"
  using assms by blast

lemma the_firmness_shared_by_several_virtues_identifies_their_proper_acts_only_under_an_extra_assumption:
  fixes staysFirm praisedPreciselyForPersistence :: "'v \<Rightarrow> bool"
    and temperance :: "'v"
  assumes "staysFirm temperance"
    "\<forall> v. staysFirm v \<longrightarrow> praisedPreciselyForPersistence v"
  shows "praisedPreciselyForPersistence temperance"
  using assms by blast

lemma ciceros_comparison_with_superstition_identifies_a_form_of_persistence_that_fails_the_due_measure:
  fixes continues warranted virtuousPerseverance :: "'a \<Rightarrow> bool"
    and stubborn :: "'a"
  assumes "continues stubborn"
    "\<not> warranted stubborn"
    "\<forall> a. virtuousPerseverance a \<longrightarrow> warranted a"
  shows "\<exists> a. continues a \<and> \<not> virtuousPerseverance a"
  by (rule stubborn_adherence_can_fail_the_measure_even_while_it_continues[where stubborn=stubborn and continues=continues and warranted=warranted and virtuousPerseverance=virtuousPerseverance]) (use assms in auto)+

lemma obstinacy_can_arise_from_desire_to_display_excellence_and_still_oppose_perseverance_by_its_own_species:
  fixes tooPersistent seeksDisplay directlyOpposesPerseverance linkedToVainglory :: "'v \<Rightarrow> bool"
    and obstinacy :: "'v"
  assumes "tooPersistent obstinacy"
    "seeksDisplay obstinacy"
    "\<forall> v. tooPersistent v \<longrightarrow> directlyOpposesPerseverance v"
    "\<forall> v. seeksDisplay v \<longrightarrow> linkedToVainglory v"
  shows "directlyOpposesPerseverance obstinacy \<and> linkedToVainglory obstinacy"
  by (rule a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes[where vice=obstinacy and defectiveInMatter=tooPersistent and causedByPride=seeksDisplay and directlyOpposesFortitude=directlyOpposesPerseverance and opposedToHumilityByCause=linkedToVainglory]) (use assms in auto)+

lemma pleasure_in_a_chosen_end_is_compatible_with_opposite_evaluations_of_warranted_and_stubborn_continuance:
  fixes pleasedByEnd warranted :: "'a \<Rightarrow> bool"
    and sound stubborn :: "'a"
  assumes "pleasedByEnd sound \<and> warranted sound"
    "pleasedByEnd stubborn \<and> \<not> warranted stubborn"
  shows "(\<exists> a. pleasedByEnd a \<and> warranted a) \<and> \<not> (\<forall> a. pleasedByEnd a \<longrightarrow> warranted a)"
  using assms by blast

lemma persisting_is_the_specific_ground_of_praise_for_perseverance_although_other_virtues_can_also_remain_firm:
  fixes remainsFirm praisedForPersistence :: "'v \<Rightarrow> bool"
    and continence :: "'v"
  assumes "remainsFirm continence"
    "\<not> praisedForPersistence continence"
  shows "\<not> (\<forall> v. remainsFirm v \<longrightarrow> praisedForPersistence v)"
  using assms by blast

end
