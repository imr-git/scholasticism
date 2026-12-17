theory The_Counterfactual_Of_Eve_And_The_Purity_Of_Mary
  imports Aquinas_Paradise Material_Descent_And_The_Active_Line_Of_Generation
begin

lemma presence_in_both_parents_requires_a_rule_identifying_the_relevant_kind_of_presence_to_yield_the_same_transmission:
  fixes father mother :: "'p"
    and preexistsIn transmits :: "'p \<Rightarrow> bool"
  assumes "preexistsIn father \<and> preexistsIn mother"
    "\<forall> p. preexistsIn p \<longrightarrow> transmits p"
  shows "transmits father \<and> transmits mother"
  using assms by blast

lemma the_two_parents_can_share_the_predicate_of_ancestral_presence_without_both_satisfying_the_active_role_required_in_the_historical_argument:
  fixes father mother :: "'p"
    and preexists active material transmits :: "'p \<Rightarrow> bool"
  assumes "preexists father \<and> preexists mother"
    "active father \<and> material mother \<and> \<not> active mother"
    "\<forall> p. transmits p \<longrightarrow> active p"
  shows "(active father \<and> material mother \<and> \<not> transmits mother) \<and> \<not> (\<forall> p. preexists p \<longrightarrow> transmits p)"
  using assms by blast

lemma the_objection_from_maternal_matter_to_inherited_fault_depends_on_the_inference_from_natural_susceptibility_to_actual_penal_mortality:
  fixes child :: "'p"
    and susceptible mustDie penalty inherited :: "'p \<Rightarrow> bool"
  assumes "susceptible child"
    "\<forall> p. susceptible p \<longrightarrow> mustDie p"
    "\<forall> p. mustDie p \<longrightarrow> penalty p"
    "\<forall> p. penalty p \<longrightarrow> inherited p"
  shows "mustDie child \<and> inherited child"
  using assms by blast

lemma the_preservation_attached_to_original_justice_blocks_necessary_mortality_even_where_the_childs_body_is_materially_dissoluble:
  fixes child :: "'p"
    and obedient endowed preserved dissoluble mustDie exposedToHarm :: "'p \<Rightarrow> bool"
  assumes "obedient child"
    "endowed child"
    "dissoluble child"
    "\<forall> p. obedient p \<longrightarrow> endowed p \<longrightarrow> preserved p"
    "\<forall> p. preserved p \<longrightarrow> \<not> mustDie p \<and> \<not> exposedToHarm p"
  shows "(dissoluble child \<and> \<not> mustDie child \<and> \<not> exposedToHarm child) \<and> \<not> (\<forall> p. dissoluble p \<longrightarrow> mustDie p)"
proof -
 note r = conditional_preservation_differs_from_intrinsic_indissolubility[where adam=child and obedient=obedient and endowed=endowed and preserved=preserved and dissolubleByNature=dissoluble, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

lemma the_purification_in_john_damascene_yields_a_maternal_route_only_if_the_need_for_purification_has_no_independent_ground:
  fixes mary :: "'p"
    and purificationNeeded maternalRoute :: "'p \<Rightarrow> bool"
  assumes "purificationNeeded mary"
    "\<forall> p. \<not> maternalRoute p \<longrightarrow> \<not> purificationNeeded p"
  shows "maternalRoute mary"
  using assms by blast

lemma the_holiness_befitting_gods_house_supplies_a_ground_for_purification_even_when_no_maternal_transmission_requires_it:
  fixes mary :: "'p"
    and receivesGod purityFitting purified maternalRoute :: "'p \<Rightarrow> bool"
  assumes "receivesGod mary"
    "\<forall> p. receivesGod p \<longrightarrow> purityFitting p"
    "\<forall> p. purityFitting p \<longrightarrow> purified p"
    "\<not> maternalRoute mary"
  shows "(purityFitting mary \<and> purified mary \<and> \<not> maternalRoute mary) \<and> \<not> (\<forall> p. purified p \<longrightarrow> maternalRoute p)"
  using assms by blast

lemma pauls_one_ancestor_identified_as_adam_excludes_a_second_transmitting_ancestor_under_the_reading_assumed_by_the_counterauthority:
  fixes adam eve :: "'p"
    and transmits counted :: "'p \<Rightarrow> bool"
  assumes "eve \<noteq> adam"
    "\<forall> p. counted p \<longrightarrow> p = adam"
    "\<forall> p. transmits p \<longrightarrow> counted p"
    "counted adam"
  shows "(counted adam \<and> \<not> transmits eve) \<and> \<not> (\<forall> p. p = eve \<or> p = adam \<longrightarrow> transmits p)"
  using assms by metis

lemma the_two_parental_counterfactuals_give_opposite_results_only_under_the_active_source_account_of_ancestry:
  fixes eveOnly adamOnly :: "'p"
    and paternalFault maternalFault activeLine contracts :: "'p \<Rightarrow> bool"
  assumes "\<not> paternalFault eveOnly \<and> maternalFault eveOnly"
    "paternalFault adamOnly \<and> \<not> maternalFault adamOnly"
    "\<forall> p. activeLine p \<longleftrightarrow> paternalFault p"
    "\<forall> p. contracts p \<longleftrightarrow> activeLine p"
  shows "(\<not> contracts eveOnly \<and> contracts adamOnly) \<and> \<not> (\<forall> p. maternalFault p \<longleftrightarrow> contracts p)"
proof -
 have h: "\<not> contracts eveOnly" by (rule the_parental_counterfactual_depends_on_the_historical_generation_model[where child=eveOnly and paternalFault=paternalFault and activeLineFromFallenParent=activeLine and contracts=contracts]; use assms(1,3,4) in blast)
 from h assms show ?thesis by blast
qed

end
