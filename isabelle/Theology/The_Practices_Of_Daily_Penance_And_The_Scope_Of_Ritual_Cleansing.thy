theory The_Practices_Of_Daily_Penance_And_The_Scope_Of_Ritual_Cleansing
  imports Lombard_Satisfaction_And_Confession_Arguments Particular_Avoidability_And_The_Movement_Of_Existing_Charity
begin

lemma a_sufficient_penitential_movement_would_exclude_the_role_of_an_exterior_practice_only_if_sufficiency_excluded_every_disposing_cause:
  fixes rite :: "'r"
    and contributes :: "'r \<Rightarrow> bool"
    and inwardSuffices :: "bool"
  assumes "inwardSuffices"
    "\<forall> r. inwardSuffices \<longrightarrow> \<not> contributes r"
  shows "\<not> contributes rite"
  using assms by blast

lemma a_practice_that_moves_the_person_to_penitence_can_contribute_through_its_effect_on_the_will:
  fixes rite :: "'r"
    and person :: "'p"
    and inclines :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and rejects pardoned :: "'p \<Rightarrow> bool"
  assumes "inclines rite person"
    "\<forall> r p. inclines r p \<longrightarrow> rejects p"
    "\<forall> p. rejects p \<longrightarrow> pardoned p"
  shows "rejects person \<and> pardoned person"
  using assms by blast

lemma equal_reference_of_the_practice_to_each_venial_fault_would_imply_discharge_of_all_if_every_personal_obstacle_were_excluded:
  fixes firstFault :: "'f"
    and withinScope cleared :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. withinScope f"
    "cleared firstFault"
    "\<forall> f. withinScope f \<longrightarrow> cleared firstFault \<longrightarrow> cleared f"
  shows "\<forall> f. cleared f"
  using assms by blast

lemma a_single_practice_can_extend_to_both_faults_while_actual_attachment_blocks_its_effect_for_one:
  fixes released retained :: "'f"
    and scope attached cleared :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. scope f"
    "\<not> attached released \<and> attached retained"
    "\<forall> f. scope f \<longrightarrow> \<not> attached f \<longrightarrow> cleared f"
    "\<forall> f. attached f \<longrightarrow> \<not> cleared f"
  shows "(cleared released \<and> \<not> cleared retained) \<and> released \<noteq> retained"
  using assms by blast

lemma little_penal_burden_would_preclude_full_discharge_under_an_exclusively_penal_measure_of_the_remedy:
  fixes act :: "'a"
    and bearsFullWeight dischargesAll :: "'a \<Rightarrow> bool"
  assumes "\<not> bearsFullWeight act"
    "\<forall> a. dischargesAll a \<longrightarrow> bearsFullWeight a"
  shows "\<not> dischargesAll act"
  using assms by blast

lemma two_acts_can_agree_in_remission_of_guilt_while_the_fervor_accounting_for_discharge_of_penalty_differs:
  fixes less more :: "'a"
    and guiltRemoved allDebtRemoved ferventEnough :: "'a \<Rightarrow> bool"
  assumes "guiltRemoved less \<and> guiltRemoved more"
    "\<not> ferventEnough less \<and> ferventEnough more"
    "\<forall> a. allDebtRemoved a \<longleftrightarrow> ferventEnough a"
  shows "(guiltRemoved less \<and> \<not> allDebtRemoved less) \<and> (guiltRemoved more \<and> allDebtRemoved more) \<and> less \<noteq> more"
  using assms by blast

lemma the_lords_prayer_spoken_by_two_people_can_convey_a_truthful_petition_in_one_and_an_unfulfilled_profession_in_the_other:
  fixes sincere unyielding :: "'p"
    and recites forgives truthfulPrayer :: "'p \<Rightarrow> bool"
  assumes "recites sincere"
    "recites unyielding"
    "forgives sincere"
    "\<not> forgives unyielding"
    "\<forall> p. truthfulPrayer p \<longleftrightarrow> recites p \<and> forgives p"
  shows "truthfulPrayer sincere \<and> \<not> truthfulPrayer unyielding \<and> \<not> (\<forall> p. recites p \<longrightarrow> truthfulPrayer p)"
  by (rule the_petition_for_forgiveness_requires_the_truth_of_the_professed_forgiveness_of_others[where sincere=sincere and unyielding=unyielding and recites=recites and forgives=forgives and truthfulPrayer=truthfulPrayer, OF assms(1-5)])

lemma infused_grace_expressed_in_movement_explicit_rejection_and_fervent_reverence_supply_three_routes_to_the_relevant_condition:
  fixes infuses explicit fervent rejects :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. infuses a \<longrightarrow> explicit a \<or> fervent a"
    "\<forall> a. explicit a \<longrightarrow> rejects a"
    "\<forall> a. fervent a \<longrightarrow> rejects a"
  shows "\<forall> a. infuses a \<or> explicit a \<or> fervent a \<longrightarrow> rejects a"
proof -
  have h: "\<forall>a. explicit a \<or> fervent a \<longrightarrow> rejects a" by (rule explicit_detestation_and_fervent_reverence_can_reach_the_same_penitential_condition[where explicitlyDetests=explicit and ferventlyReveres=fervent and rejectsFault=rejects, OF assms(2,3)])
  from h assms(1) show ?thesis by blast
qed

lemma the_accusers_in_john_eight_would_count_as_counterexamples_if_ceremonial_remission_meant_pardon_of_a_moral_venial_fault:
  fixes accuser :: "'p"
    and mortalRemains cleansed venialPardoned :: "'p \<Rightarrow> bool"
  assumes "mortalRemains accuser \<and> cleansed accuser"
    "\<forall> p. cleansed p \<longrightarrow> venialPardoned p"
  shows "\<exists> p. mortalRemains p \<and> venialPardoned p"
  using assms by blast

lemma the_legal_impurity_removed_by_the_ceremony_can_differ_from_the_moral_fault_whose_pardon_requires_grace:
  fixes person :: "'p"
    and impurity fault :: "'x"
    and legal :: "'x \<Rightarrow> bool"
    and cleared :: "'p \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "cleared person impurity"
    "legal impurity \<and> \<not> legal fault"
    "\<forall> x. cleared person x \<longrightarrow> legal x"
  shows "(cleared person impurity \<and> \<not> cleared person fault) \<and> impurity \<noteq> fault"
  using assms by blast

lemma absence_of_new_infusion_would_leave_a_mortal_fault_unremitted_while_a_venial_fault_was_pardoned_if_this_were_possible_in_the_same_recipient:
  fixes person :: "'p"
    and venialPardon mortalPardon newGift :: "'p \<Rightarrow> bool"
  assumes "venialPardon person \<and> \<not> newGift person"
    "\<forall> p. mortalPardon p \<longrightarrow> newGift p"
  shows "venialPardon person \<and> \<not> mortalPardon person"
  using assms by blast

lemma lack_of_a_new_infusion_differs_from_lack_of_the_existing_grace_needed_for_its_act:
  fixes person :: "'p"
    and grave habit acts venialPardon :: "'p \<Rightarrow> bool"
  assumes "grave person"
    "\<forall> p. grave p \<longrightarrow> \<not> habit p"
    "\<forall> p. venialPardon p \<longrightarrow> acts p"
    "\<forall> p. acts p \<longrightarrow> habit p"
  shows "\<not> acts person \<and> \<not> venialPardon person"
  using assms by blast

lemma transferring_separate_remission_from_two_venial_faults_to_a_venial_and_a_mortal_fault_requires_a_rule_about_distance:
  fixes first second mortal :: "'f"
    and further :: "'f \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
    and separatelyPardoned :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "separatelyPardoned first second"
    "further first mortal second"
    "\<forall> x y z. separatelyPardoned x z \<longrightarrow> further x y z \<longrightarrow> separatelyPardoned x y"
  shows "separatelyPardoned first mortal"
  using assms by blast

lemma retaining_one_venial_fault_can_leave_the_graced_act_by_which_another_is_remitted_while_retaining_a_mortal_fault_cannot:
  fixes venialCase graveCase :: "'p"
    and oneVenial retainedGrave acts grace :: "'p \<Rightarrow> bool"
  assumes "oneVenial venialCase \<and> acts venialCase"
    "retainedGrave graveCase"
    "\<forall> p. acts p \<longrightarrow> grace p"
    "\<forall> p. retainedGrave p \<longrightarrow> \<not> grace p"
  shows "(oneVenial venialCase \<and> grace venialCase) \<and> (\<not> grace graveCase \<and> \<not> acts graveCase)"
  using assms by blast

lemma the_prison_and_the_last_coin_in_matthew_five_require_a_figurative_identification_to_speak_of_mortal_and_venial_guilt:
  fixes person :: "'p"
    and released paidLast venialCleared :: "'p \<Rightarrow> bool"
  assumes "released person"
    "\<forall> p. released p \<longrightarrow> paidLast p"
    "\<forall> p. paidLast p \<longrightarrow> venialCleared p"
  shows "paidLast person \<and> venialCleared person"
  using assms by blast

lemma under_the_gloss_on_the_meaning_of_nonimputation_in_romans_four_even_a_venial_pardon_requires_the_grace_excluded_by_a_retained_grave_fault:
  fixes person :: "'p"
    and grave grace nonimputed venialPardoned :: "'p \<Rightarrow> bool"
  assumes "grave person"
    "\<forall> p. grave p \<longrightarrow> \<not> grace p"
    "\<forall> p. venialPardoned p \<longrightarrow> nonimputed p"
    "\<forall> p. nonimputed p \<longrightarrow> grace p"
  shows "\<not> venialPardoned person"
proof -
  have needed: "\<forall>p. venialPardoned p \<longrightarrow> grace p" using assms(3,4) by blast
  show ?thesis by (rule an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault[where person=person and mortalFaultRemains=grave and hasGrace=grace and venialFaultRemitted=venialPardoned, OF assms(1,2) needed])
qed

end
