theory The_Impaired_State_And_The_Antecedent_Knowledge_That_Changes_Attribution_Disputed
  imports An_Occasion_Of_Scandal_An_Optional_Counsel_And_The_Demands_Of_Public_Office_Disputed
begin

lemma absence_of_a_name_for_an_opposite_does_not_imply_absence_of_a_contrary_disposition:
  fixes named :: "'v \<Rightarrow> bool"
    and contrary :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and vice unnamed :: "'v"
  assumes "contrary vice unnamed"
    "\<not> named unnamed"
  shows "\<not> (\<forall> v. contrary vice v \<longrightarrow> named v)"
  using assms by blast

lemma an_agent_may_choose_an_antecedent_act_although_the_consequent_impairment_is_unwanted:
  fixes chosen :: "'a \<Rightarrow> bool"
    and leadsTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and prior impairment :: "'a"
  assumes "chosen prior"
    "\<not> chosen impairment"
    "leadsTo prior impairment"
  shows "leadsTo prior impairment \<and> prior \<noteq> impairment"
  using assms by blast

lemma the_unrestricted_imputation_of_anothers_impairment_to_an_invitation_requires_a_further_premise_about_the_inviters_responsibility:
  fixes contributes culpableInvitation :: "'a \<Rightarrow> bool"
    and invitation :: "'a"
  assumes "contributes invitation"
    "\<forall> a. contributes a \<longrightarrow> culpableInvitation a"
  shows "culpableInvitation invitation"
  using assms by blast

lemma deferring_a_correction_that_would_worsen_the_fault_does_not_show_that_there_was_no_fault:
  fixes worsens promotesAmendment requiredRemedy :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "worsens correction"
    "\<forall> a. worsens a \<longrightarrow> \<not> promotesAmendment a"
    "\<forall> a. requiredRemedy a \<longrightarrow> promotesAmendment a"
  shows "\<not> requiredRemedy correction"
  by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end[where warning=correction and worsens=worsens and aptForAmendment=promotesAmendment and requiredAsRemedy=requiredRemedy]) (use assms in auto)+

lemma the_prohibition_in_romans_thirteen_can_concern_a_knowing_choice_while_an_unforeseen_state_lacks_that_ground_of_fault:
  fixes impaired knowinglyOrNegligentlyCaused culpable :: "'a \<Rightarrow> bool"
    and unforeseen :: "'a"
  assumes "impaired unforeseen"
    "\<not> knowinglyOrNegligentlyCaused unforeseen"
    "\<forall> a. culpable a \<longrightarrow> knowinglyOrNegligentlyCaused a"
  shows "\<exists> a. impaired a \<and> \<not> culpable a"
  by (rule unforeseen_intoxication_can_diverge_from_a_culpable_choice[where event=unforeseen and intoxicated=impaired and knowinglyOrNegligentlyCaused=knowinglyOrNegligentlyCaused and culpableOnThisGround=culpable]) (use assms in auto)+

lemma aristotles_rare_opposite_can_lack_a_standard_name_and_still_exemplify_a_defect_of_measure:
  fixes underInsensibility lacksDistinctName defectOfMeasure :: "'v \<Rightarrow> bool"
    and opposite :: "'v"
  assumes "underInsensibility opposite"
    "lacksDistinctName opposite"
    "\<forall> v. underInsensibility v \<longrightarrow> defectOfMeasure v"
  shows "\<exists> v. lacksDistinctName v \<and> defectOfMeasure v"
  using assms by blast

lemma failure_to_choose_the_consequent_state_does_not_remove_a_voluntary_disorder_of_the_antecedent_act:
  fixes chosen disordered :: "'a \<Rightarrow> bool"
    and antecedent consequent :: "'a"
  assumes "chosen antecedent \<and> disordered antecedent"
    "\<not> chosen consequent"
  shows "chosen antecedent \<and> disordered antecedent \<and> antecedent \<noteq> consequent"
  using assms by blast

lemma the_knowledge_relevant_to_responsibility_can_differ_between_the_drinker_and_the_person_who_issued_an_invitation:
  fixes relevantKnowledge lacksExcuse :: "'p \<Rightarrow> bool"
    and receiver inviter :: "'p"
  assumes "\<not> relevantKnowledge receiver"
    "\<not> relevantKnowledge inviter"
    "\<forall> p. lacksExcuse p \<longrightarrow> relevantKnowledge p"
  shows "\<not> lacksExcuse receiver \<and> \<not> lacksExcuse inviter"
  using assms by blast

lemma augustines_preference_for_instructing_an_erring_multitude_fits_the_measure_of_correction_by_its_end:
  fixes worsens fit obligatory :: "'a \<Rightarrow> bool"
    and proposed :: "'a"
  assumes "worsens proposed"
    "\<forall> a. worsens a \<longrightarrow> \<not> fit a"
    "\<forall> a. obligatory a \<longrightarrow> fit a"
  shows "\<not> obligatory proposed"
  by (rule deferring_a_correction_that_would_worsen_the_fault_does_not_show_that_there_was_no_fault[where correction=proposed and worsens=worsens and promotesAmendment=fit and requiredRemedy=obligatory]) (use assms in auto)+

lemma repetition_alone_supplies_no_criterion_for_reclassifying_a_case_if_what_the_agent_knows_and_wills_is_held_fixed:
  fixes frequent known :: "'a \<Rightarrow> bool"
    and typeOfEpisode :: "'a"
  assumes "frequent typeOfEpisode"
    "\<not> known typeOfEpisode"
  shows "\<not> (\<forall> a. frequent a \<longrightarrow> known a)"
  using assms by blast

lemma the_general_category_of_excess_does_not_by_itself_identify_a_willingness_to_lose_rational_control:
  fixes excessive acceptsLossOfEnd :: "'a \<Rightarrow> bool"
    and smaller :: "'a"
  assumes "excessive smaller"
    "\<not> acceptsLossOfEnd smaller"
  shows "\<not> (\<forall> a. excessive a \<longrightarrow> acceptsLossOfEnd a)"
  by (rule a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end[where desire=smaller and exceedsMeasure=excessive and abandonsDueEnd=acceptsLossOfEnd]) (use assms in auto)+

lemma the_historical_therapeutic_objection_needs_to_show_that_the_disabling_effect_is_required_for_the_intended_end:
  fixes servesAim disables :: "'a \<Rightarrow> bool"
    and alternative :: "'a"
  assumes "servesAim alternative"
    "\<not> disables alternative"
  shows "\<not> (\<forall> a. servesAim a \<longrightarrow> disables a)"
  using assms by blast

datatype antecedent_of_impairment = Innocent_Surprise | Recognizes_Excess_Only | Accepts_Impairment
datatype judgment_of_antecedent = Excusable_Case | Venial_Case | Mortal_Case
fun by_antecedent_of_impairment :: "antecedent_of_impairment \<Rightarrow> judgment_of_antecedent" where
  "by_antecedent_of_impairment Innocent_Surprise = Excusable_Case"
| "by_antecedent_of_impairment Recognizes_Excess_Only = Venial_Case"
| "by_antecedent_of_impairment Accepts_Impairment = Mortal_Case"

lemma aquinass_three_epistemic_cases_distinguish_surprise_awareness_of_excess_and_deliberately_accepted_impairment: "\<forall>a. by_antecedent_of_impairment a = Mortal_Case \<longleftrightarrow> a = Accepts_Impairment"
  by (rule allI, rename_tac a, case_tac a) simp_all

lemma repeated_experience_bears_on_aquinass_judgment_through_the_knowledge_it_is_assumed_to_supply:
  fixes repeatedExperience foreknows stillChooses knowinglyAccepts :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "repeatedExperience person"
    "\<forall> p. repeatedExperience p \<longrightarrow> foreknows p"
    "stillChooses person"
    "\<forall> p. foreknows p \<longrightarrow> stillChooses p \<longrightarrow> knowinglyAccepts p"
  shows "knowinglyAccepts person"
  using assms by blast

lemma the_case_of_known_deliberate_impairment_meets_a_ground_for_gravity_that_does_not_apply_to_every_lesser_excess:
  fixes knowinglyPrefers voluntarilyDisables graveByChoice :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "knowinglyPrefers act"
    "\<forall> a. knowinglyPrefers a \<longrightarrow> voluntarilyDisables a"
    "\<forall> a. voluntarilyDisables a \<longrightarrow> graveByChoice a"
  shows "graveByChoice act"
  by (rule choosing_known_impairment_has_a_different_moral_description_from_unforeseen_loss[where act=act and knowinglyPrefersImpairment=knowinglyPrefers and voluntarilyDisablesReason=voluntarilyDisables and graveByChoice=graveByChoice]) (use assms in auto)+

lemma relative_fitness_for_a_person_and_the_necessity_of_a_particular_side_effect_are_two_separate_questions:
  fixes servesAim disables :: "'a \<Rightarrow> bool"
    and alternative :: "'a"
  assumes "servesAim alternative"
    "\<not> disables alternative"
  shows "\<not> (\<forall> a. servesAim a \<longrightarrow> disables a)"
  by (rule the_historical_therapeutic_objection_needs_to_show_that_the_disabling_effect_is_required_for_the_intended_end[where alternative=alternative and servesAim=servesAim and disables=disables]) (use assms in auto)+

end
