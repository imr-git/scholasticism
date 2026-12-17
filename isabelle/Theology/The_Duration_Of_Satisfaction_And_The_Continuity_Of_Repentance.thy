theory The_Duration_Of_Satisfaction_And_The_Continuity_Of_Repentance
  imports Two_Orders_Of_Remedy_And_The_Institution_Of_Penance
begin

lemma immediate_remission_would_end_the_use_of_penance_if_removal_of_past_fault_were_its_only_end:
  fixes now :: "'t"
    and remitted outstanding needsPenance :: "'t \<Rightarrow> bool"
  assumes "remitted now"
    "\<forall> t. remitted t \<longrightarrow> \<not> outstanding t"
    "\<forall> t. needsPenance t \<longrightarrow> outstanding t"
  shows "\<not> needsPenance now"
  using assms by blast

lemma the_immediate_remission_of_a_past_offense_leaves_a_prospective_reason_to_persevere:
  fixes now :: "'t"
    and pardoned danger continuingPurpose :: "'t \<Rightarrow> bool"
  assumes "pardoned now"
    "danger now"
    "\<forall> t. danger t \<longrightarrow> continuingPurpose t"
  shows "(pardoned now \<and> continuingPurpose now) \<and> \<not> (\<forall> t. pardoned t \<longrightarrow> \<not> continuingPurpose t)"
  using assms by blast

lemma if_every_penitential_act_belonged_exclusively_to_beginners_progress_would_exclude_all_further_penance:
  fixes advanced :: "'p"
    and penitent beginner :: "'p \<Rightarrow> bool"
  assumes "\<not> beginner advanced"
    "\<forall> p. penitent p \<longrightarrow> beginner p"
  shows "\<not> penitent advanced"
  using assms by blast

lemma pauls_acknowledgment_of_his_former_persecution_places_interior_penitence_in_a_person_already_exercising_an_advanced_office:
  fixes paul :: "'p"
    and holdsApostolicOffice condemnsFormerAct inwardPenance beginner :: "'p \<Rightarrow> bool"
  assumes "holdsApostolicOffice paul"
    "condemnsFormerAct paul"
    "\<forall> p. condemnsFormerAct p \<longrightarrow> inwardPenance p"
    "\<forall> p. holdsApostolicOffice p \<longrightarrow> \<not> beginner p"
  shows "inwardPenance paul \<and> \<not> (\<forall> p. inwardPenance p \<longrightarrow> beginner p)"
  using assms by blast

lemma a_finite_canonical_term_would_limit_every_penitential_obligation_if_the_canons_term_governed_the_entire_practice:
  fixes afterTerm :: "'t"
    and withinTerm owesPenance :: "'t \<Rightarrow> bool"
  assumes "\<not> withinTerm afterTerm"
    "\<forall> t. owesPenance t \<longrightarrow> withinTerm t"
  shows "\<not> owesPenance afterTerm"
  using assms by blast

lemma the_canons_limit_the_duration_of_the_assigned_work_while_leaving_interior_disapproval_possible_afterward:
  fixes afterTerm :: "'t"
    and disapproves complete owesWork :: "'t \<Rightarrow> bool"
  assumes "disapproves afterTerm"
    "complete afterTerm"
    "\<forall> t. complete t \<longrightarrow> \<not> owesWork t"
  shows "(disapproves afterTerm \<and> \<not> owesWork afterTerm) \<and> \<not> (\<forall> t. disapproves t \<longrightarrow> owesWork t)"
proof -
  have h: "disapproves afterTerm \<and> \<not> owesWork afterTerm" by (rule ending_a_finite_satisfaction_is_compatible_with_continuing_to_reject_the_fault[where laterDay=afterTerm and stillRejectsFault=disapproves and hasCompletedSatisfaction=complete and owesFurtherPerformance=owesWork, OF assms(1-3)])
  from h show ?thesis by blast
qed

lemma the_warning_about_losing_sorrow_and_pardon_distinguishes_a_genuine_beginning_from_perseverance_to_the_end:
  fixes initial last :: "'s"
    and genuine perseveres sufficient :: "'s \<Rightarrow> bool"
  assumes "genuine initial"
    "\<not> perseveres initial"
    "perseveres last"
    "sufficient last"
    "\<forall> t. sufficient t \<longrightarrow> perseveres t"
  shows "(genuine initial \<and> \<not> sufficient initial) \<and> sufficient last \<and> \<not> (\<forall> t. genuine t \<longrightarrow> sufficient t)"
proof -
  note h = continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose[where initial=initial and last=last and genuine=genuine and perseveres=perseveres and sufficientToEnd=sufficient, OF assms(1-5)]
  from h show ?thesis by blast
qed

lemma the_saints_can_disapprove_of_past_faults_without_the_sorrow_to_which_the_present_life_is_susceptible:
  fixes way glory :: "'s"
    and disapproves susceptible grieves :: "'s \<Rightarrow> bool"
  assumes "disapproves way \<and> disapproves glory"
    "susceptible way \<and> \<not> susceptible glory"
    "\<forall> s. disapproves s \<longrightarrow> susceptible s \<longrightarrow> grieves s"
    "\<forall> s. grieves s \<longrightarrow> susceptible s"
  shows "(grieves way \<and> \<not> grieves glory) \<and> \<not> (\<forall> s. disapproves s \<longrightarrow> grieves s)"
  using assms by blast

lemma jeremiahs_command_to_cease_weeping_would_interrupt_every_penance_if_every_penitential_state_were_weeping:
  fixes respite :: "'t"
    and tears penitence :: "'t \<Rightarrow> bool"
  assumes "\<not> tears respite"
    "\<forall> t. penitence t \<longrightarrow> tears t"
  shows "\<not> (\<forall> t. penitence t)"
  using assms by blast

lemma reward_for_the_finished_exterior_work_allows_tears_to_cease_while_the_penitential_resolution_continues:
  fixes after :: "'t"
    and fullRemission owesTears resolution :: "'t \<Rightarrow> bool"
  assumes "fullRemission after"
    "\<forall> t. fullRemission t \<longrightarrow> \<not> owesTears t"
    "resolution after"
  shows "(resolution after \<and> \<not> owesTears after) \<and> \<not> (\<forall> t. resolution t \<longrightarrow> owesTears t)"
  using assms by blast

lemma joy_over_the_good_work_of_repenting_would_rule_out_present_sorrow_under_an_unrestricted_incompatibility:
  fixes person :: "'p"
    and doesGoodWork rejoices grieves :: "'p \<Rightarrow> bool"
  assumes "doesGoodWork person"
    "\<forall> p. doesGoodWork p \<longrightarrow> rejoices p"
    "\<forall> p. rejoices p \<longrightarrow> \<not> grieves p"
  shows "\<not> grieves person"
  using assms by blast

lemma sorrow_over_the_fault_and_joy_over_its_just_disapproval_have_different_objects_even_in_the_same_person:
  fixes fault itsDisapproval :: "'o"
    and approves disapproves :: "'o \<Rightarrow> bool"
  assumes "disapproves fault"
    "approves itsDisapproval"
    "\<forall> x. approves x \<longrightarrow> \<not> disapproves x"
  shows "(disapproves fault \<and> approves itsDisapproval) \<and> fault \<noteq> itsDisapproval"
  using assms by metis

lemma pauls_command_to_console_would_forbid_every_continuing_sorrow_if_consolation_always_erased_sorrow_entirely:
  fixes occasion :: "'t"
    and consoled grieves :: "'t \<Rightarrow> bool"
  assumes "consoled occasion"
    "\<forall> t. consoled t \<longrightarrow> \<not> grieves t"
  shows "\<not> (\<forall> t. grieves t)"
  using assms by blast

lemma moderating_sorrow_so_that_it_does_not_overwhelm_the_penitent_is_compatible_with_some_sorrow_remaining:
  fixes consoled :: "'s"
    and moderate excessive someSorrow :: "'s \<Rightarrow> bool"
  assumes "moderate consoled"
    "\<forall> s. moderate s \<longrightarrow> someSorrow s \<and> \<not> excessive s"
  shows "(someSorrow consoled \<and> \<not> excessive consoled) \<and> \<not> (\<forall> s. \<not> excessive s \<longrightarrow> \<not> someSorrow s)"
  using assms by blast

lemma guarding_penitential_sorrow_is_expressed_as_maintaining_a_resolution_against_a_new_will_to_sin:
  fixes occasion :: "'s"
    and guarded formsContraryWill keepsPurpose :: "'s \<Rightarrow> bool"
  assumes "guarded occasion"
    "\<forall> s. guarded s \<longrightarrow> keepsPurpose s"
    "\<forall> s. keepsPurpose s \<longrightarrow> \<not> formsContraryWill s"
  shows "keepsPurpose occasion \<and> \<not> formsContraryWill occasion"
  using assms by blast

lemma sleep_supplies_an_interval_in_which_a_habitual_resolution_survives_the_interruption_of_a_conscious_penitential_act:
  fixes night :: "'t"
    and resolved considering asleep :: "'t \<Rightarrow> bool"
  assumes "resolved night"
    "asleep night"
    "\<forall> t. asleep t \<longrightarrow> \<not> considering t"
  shows "(\<exists> t. resolved t \<and> \<not> considering t) \<and> \<not> (\<forall> t. resolved t \<longrightarrow> considering t)"
proof -
  have h: "\<exists>t. resolved t \<and> \<not> considering t" by (rule continuous_habitual_disapproval_does_not_require_an_uninterrupted_conscious_act[where interval=night and habitualDisapproval=resolved and presentlyThinkingOfFault=considering and attendingElsewhere=asleep, OF assms(1-3)])
  from h show ?thesis by blast
qed

end
