theory Contempt_Impossibility_And_The_Gravity_Of_A_Refusal_Disputed
  imports The_Limits_Of_Human_Authority_And_The_Object_Of_A_Command_Disputed First_Fault_And_Pride
begin

lemma ambroses_broad_identification_would_make_every_sin_grave_if_disobedience_kept_the_same_sense_throughout:
  fixes sin disobedience grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> disobedience a"
    "\<forall> a. disobedience a \<longrightarrow> grave a"
  shows "\<forall> a. sin a \<longrightarrow> grave a"
  using assms by blast

lemma the_inference_from_vainglory_to_a_light_fault_assumes_that_an_effect_cannot_be_graver_than_its_disposition:
  fixes disposesToward :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and grave :: "'a \<Rightarrow> bool"
    and vainglory refusal :: "'a"
  assumes "disposesToward vainglory refusal"
    "\<not> grave vainglory"
    "\<forall> a c. disposesToward a c \<longrightarrow> grave c \<longrightarrow> grave a"
  shows "\<not> grave refusal"
  using assms by blast

lemma incompatible_commands_would_make_grave_fault_unavoidable_only_if_every_omission_incurred_it:
  fixes commanded omitted graveFailure :: "'a \<Rightarrow> bool"
  assumes "\<exists> a. commanded a \<and> omitted a"
    "\<forall> a. commanded a \<longrightarrow> omitted a \<longrightarrow> graveFailure a"
  shows "\<exists> a. graveFailure a"
  using assms by blast

lemma the_pauline_lists_give_an_instance_of_disobedience_counted_among_grave_sins:
  fixes disobedienceToParents classedAsGrave :: "'a \<Rightarrow> bool"
    and listed :: "'a"
  assumes "disobedienceToParents listed"
    "classedAsGrave listed"
  shows "\<not> (\<forall> a. disobedienceToParents a \<longrightarrow> \<not> classedAsGrave a)"
  using assms by blast

lemma a_material_breach_under_a_different_intention_need_not_be_formal_contempt_for_a_command:
  fixes breaksCommand contemnsCommand strictlyDisobedient :: "'a \<Rightarrow> bool"
    and otherMotive :: "'a"
  assumes "breaksCommand otherMotive"
    "\<not> contemnsCommand otherMotive"
    "\<forall> a. strictlyDisobedient a \<longrightarrow> contemnsCommand a"
  shows "breaksCommand otherMotive \<and> \<not> strictlyDisobedient otherMotive"
  using assms by blast

lemma a_venial_disposition_can_precede_a_grave_refusal_without_sharing_its_grade:
  fixes disposesToward :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and grave :: "'a \<Rightarrow> bool"
    and display refusal :: "'a"
  assumes "disposesToward display refusal"
    "\<not> grave display"
    "grave refusal"
  shows "\<not> (\<forall> a b. disposesToward a b \<longrightarrow> (grave a \<longleftrightarrow> grave b))"
  using assms by blast

lemma the_principle_that_no_one_is_bound_to_the_impossible_limits_a_set_of_incompatible_commands:
  fixes possibleAsWhole bindingAsWhole :: "'b \<Rightarrow> bool"
    and setOfCommands :: "'b"
  assumes "\<not> possibleAsWhole setOfCommands"
    "\<forall> b. bindingAsWhole b \<longrightarrow> possibleAsWhole b"
  shows "\<not> bindingAsWhole setOfCommands"
  using assms by blast

lemma samuels_comparison_with_idolatry_yields_an_equal_ranking_only_if_likeness_transfers_gravity:
  fixes resembles :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and gravest :: "'a \<Rightarrow> bool"
    and refusal idolatry :: "'a"
  assumes "resembles refusal idolatry"
    "gravest idolatry"
    "\<forall> a b. resembles a b \<longrightarrow> gravest b \<longrightarrow> gravest a"
  shows "gravest refusal"
  using assms by blast

lemma rejecting_a_restraint_on_sin_only_counts_as_rejecting_a_remedy_under_a_further_identification:
  fixes restrains rejects :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and choiceUnrestrainedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and command :: "'g"
    and act :: "'a"
  assumes "restrains command act"
    "rejects command act"
    "\<forall> g a. restrains g a \<longrightarrow> rejects g a \<longrightarrow> choiceUnrestrainedBy a g"
  shows "\<exists> g. restrains g act \<and> choiceUnrestrainedBy act g"
  by (rule contempt_can_remove_a_restraint_given_by_the_spirit[where rejects=rejects and gift=command]) (use assms in auto)+

lemma the_objection_from_romans_five_ranks_a_first_cause_above_later_faults_using_a_moral_reading_of_causal_priority:
  fixes priorCause graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first later :: "'a"
  assumes "priorCause first later"
    "\<forall> a b. priorCause a b \<longrightarrow> graver a b"
  shows "graver first later"
  using assms by blast

lemma contempt_for_the_person_giving_a_command_provides_a_comparison_that_limits_the_supremacy_claim:
  fixes graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and againstPerson againstCommand :: "'f"
  assumes "graver againstPerson againstCommand"
  shows "\<not> (\<forall> f. \<not> graver f againstCommand)"
  using assms by blast

lemma samuel_can_compare_disobedience_with_idolatry_for_their_shared_reference_to_contempt_without_equalizing_their_gravity:
  fixes manifestsContempt :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and refusal idolatry :: "'a"
  assumes "manifestsContempt refusal \<and> manifestsContempt idolatry"
    "graver idolatry refusal"
  shows "\<not> (\<forall> a b. manifestsContempt a \<longrightarrow> manifestsContempt b \<longrightarrow> \<not> graver a b)"
  using assms by blast

lemma the_direct_connection_with_repentance_restricts_which_rejected_goods_count_in_the_argument_about_the_spirit:
  fixes restrainsWrong leadsDirectlyToRepentance sufficientAsRemedy :: "'g \<Rightarrow> bool"
    and incidental :: "'g"
  assumes "restrainsWrong incidental"
    "\<not> leadsDirectlyToRepentance incidental"
    "\<forall> g. sufficientAsRemedy g \<longrightarrow> leadsDirectlyToRepentance g"
  shows "restrainsWrong incidental \<and> \<not> sufficientAsRemedy incidental"
  using assms by blast

lemma the_analysis_of_the_first_fault_places_inward_pride_before_the_outward_disobedience:
  fixes inordinateAspiration pride precedes :: "'a \<Rightarrow> bool"
    and interiorMotion :: "'a"
  assumes "inordinateAspiration interiorMotion"
    "\<forall> a. inordinateAspiration a \<longrightarrow> pride a"
    "precedes interiorMotion"
  shows "\<exists> a. pride a \<and> precedes a"
  by (rule an_inward_disorder_can_precede_the_outward_act_of_disobedience[where inordinateAspiration=inordinateAspiration and interiorMotion=interiorMotion]) (use assms in auto)+

end
