theory One_Regeneration_And_Repeated_Healing
  imports Stages_And_Loss_Of_Charity_Disputed The_Duration_Of_Satisfaction_And_The_Continuity_Of_Repentance
begin

lemma reading_hebrews_six_as_excluding_every_renewal_would_forbid_return_after_illumination:
  fixes person :: "'p"
    and enlightened fell canRepentAgain :: "'p \<Rightarrow> bool"
  assumes "enlightened person"
    "fell person"
    "\<forall> p. enlightened p \<longrightarrow> fell p \<longrightarrow> \<not> canRepentAgain p"
  shows "\<not> canRepentAgain person"
  using assms by blast

lemma hebrews_can_exclude_another_baptismal_death_without_excluding_a_return_to_penance:
  fixes passion baptism penance :: "'r"
    and repeatable washing :: "'r \<Rightarrow> bool"
  assumes "\<not> repeatable passion"
    "\<not> repeatable baptism"
    "repeatable penance"
    "washing baptism"
    "\<forall> r. washing r \<longrightarrow> r = baptism"
  shows "(penance \<noteq> passion \<and> penance \<noteq> baptism) \<and> \<not> washing penance \<and> washing baptism"
proof -
  note h = the_absence_of_a_second_sacrifice_or_baptism_in_hebrews_does_not_exclude_another_act_of_penance[where offering=passion and baptism=baptism and penance=penance and repeatable=repeatable, OF assms(1-3)]
  from h assms(4,5) show ?thesis by blast
qed

lemma the_parallel_with_one_baptism_would_forbid_all_repetition_if_ambroses_one_penance_had_the_same_unrestricted_scope:
  fixes first later :: "'o"
    and penitence :: "'o \<Rightarrow> bool"
  assumes "penitence first"
    "later \<noteq> first"
    "\<forall> a b. penitence a \<longrightarrow> penitence b \<longrightarrow> a = b"
  shows "\<not> penitence later"
  using assms by metis

lemma the_single_solemn_celebration_in_ambroses_text_leaves_a_later_pardon_outside_that_public_rite:
  fixes first later :: "'o"
    and solemn pardoned :: "'o \<Rightarrow> bool"
  assumes "first \<noteq> later"
    "solemn first"
    "\<forall> x. solemn x \<longrightarrow> x = first"
    "pardoned later"
  shows "(solemn first \<and> pardoned later \<and> \<not> solemn later) \<and> \<not> (\<forall> x. pardoned x \<longrightarrow> solemn x)"
proof -
  note h = a_limit_on_solemn_penance_does_not_limit_gods_pardons_to_one[where first=first and later=later and solemn=solemn and pardoned=pardoned, OF assms(1-4)]
  from h show ?thesis by blast
qed

lemma the_lack_of_a_repeated_healing_of_one_named_patient_would_bound_divine_pardon_only_on_an_exhaustive_reading_of_the_record:
  fixes penitent :: "'p"
    and twicePardoned twiceRecorded :: "'p \<Rightarrow> bool"
  assumes "\<not> twiceRecorded penitent"
    "\<forall> p. twicePardoned p \<longrightarrow> twiceRecorded p"
  shows "\<not> twicePardoned penitent"
  using assms by blast

lemma a_physicians_ability_to_treat_a_new_attack_can_extend_to_a_patient_already_treated_on_a_prior_occasion:
  fixes first recurrence :: "'t"
    and treatable treated recorded :: "'t \<Rightarrow> bool"
  assumes "first \<noteq> recurrence"
    "treated first"
    "treatable recurrence"
    "\<forall> t. treatable t \<longrightarrow> treated t"
    "\<not> recorded recurrence"
  shows "(treated first \<and> treated recurrence \<and> first \<noteq> recurrence) \<and> \<not> (\<forall> t. treated t \<longrightarrow> recorded t)"
  using assms by metis

lemma the_rigorist_reading_extends_the_exclusion_of_a_present_contrary_purpose_to_every_later_action:
  fixes first later :: "'t"
    and genuine falls :: "'t \<Rightarrow> bool"
    and after :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "after later first"
    "falls later"
    "\<forall> a b. genuine a \<longrightarrow> after b a \<longrightarrow> \<not> falls b"
  shows "\<not> genuine first"
  using assms by blast

lemma one_can_have_run_before_sitting_down_just_as_one_can_have_truly_repented_before_forming_a_later_contrary_purpose:
  fixes first later :: "'t"
    and after :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and genuine falls ran sitting :: "'t \<Rightarrow> bool"
  assumes "after later first"
    "falls later"
    "genuine first"
    "ran first \<and> sitting later"
  shows "(ran first \<and> sitting later) \<and> \<not> (\<forall> a b. after b a \<longrightarrow> falls b \<longrightarrow> \<not> genuine a)"
proof -
  note h = the_rigorist_contrapositive_requires_repentance_to_exclude_every_future_grave_fall[where earlier=first and later=later and after=after and repents=genuine and fallsGravely=falls, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma the_singleness_of_the_passion_would_impose_one_occurrence_on_every_rite_only_if_its_effects_shared_its_frequency:
  fixes baptism penance :: "'r"
    and fromPassion repeatable :: "'r \<Rightarrow> bool"
  assumes "fromPassion baptism \<and> fromPassion penance"
    "\<not> repeatable baptism"
    "\<forall> r s. fromPassion r \<longrightarrow> fromPassion s \<longrightarrow> \<not> repeatable r \<longrightarrow> \<not> repeatable s"
  shows "\<not> repeatable penance"
  using assms by blast

lemma one_passion_can_ground_both_a_single_regeneration_and_a_repeatable_medicine:
  fixes baptism penance :: "'r"
    and fromPassion generation medicine repeatable :: "'r \<Rightarrow> bool"
  assumes "fromPassion baptism \<and> fromPassion penance"
    "generation baptism \<and> medicine penance"
    "\<forall> r. generation r \<longrightarrow> \<not> repeatable r"
    "\<forall> r. medicine r \<longrightarrow> repeatable r"
  shows "((fromPassion baptism \<and> \<not> repeatable baptism) \<and> (fromPassion penance \<and> repeatable penance)) \<and> \<not> (\<forall> r. fromPassion r \<longrightarrow> \<not> repeatable r)"
  using assms by blast

lemma repeated_pardon_would_conflict_with_divine_goodness_if_it_implied_an_intention_to_encourage_new_offenses:
  fixes recurrentPardon encourages approves :: "bool"
  assumes "recurrentPardon \<longrightarrow> encourages"
    "encourages \<longrightarrow> approves"
    "\<not> approves"
  shows "\<not> recurrentPardon"
  using assms by blast

lemma the_remedy_opposes_the_fault_while_preserving_the_created_person_from_despair:
  fixes fault :: "'f"
    and person :: "'p"
    and offersRemedy opposes approves :: "'f \<Rightarrow> bool"
    and loved preserved :: "'p \<Rightarrow> bool"
  assumes "offersRemedy fault"
    "\<forall> f. offersRemedy f \<longrightarrow> opposes f"
    "\<forall> f. opposes f \<longrightarrow> \<not> approves f"
    "loved person"
    "\<forall> p. loved p \<longrightarrow> preserved p"
  shows "(opposes fault \<and> \<not> approves fault) \<and> preserved person \<and> \<not> (\<forall> f. offersRemedy f \<longrightarrow> approves f)"
proof -
  note h = readiness_to_destroy_repeated_sins_contradicts_the_objection_that_repeated_pardon_shows_approval_of_them[where recurrent=fault and offersRemedy=offersRemedy and opposes=opposes and approves=approves, OF assms(1-3)]
  from h assms(4,5) show ?thesis by blast
qed

lemma the_precept_to_forgive_the_brother_again_and_the_invocation_of_the_fathers_example_exclude_a_once_only_model_of_divine_mercy:
  fixes first later :: "'o"
    and modelsDivine urgedToForgive divineMercy :: "'o \<Rightarrow> bool"
  assumes "first \<noteq> later"
    "urgedToForgive first \<and> urgedToForgive later"
    "\<forall> x. urgedToForgive x \<longrightarrow> modelsDivine x"
    "\<forall> x. modelsDivine x \<longrightarrow> divineMercy x"
  shows "(divineMercy first \<and> divineMercy later) \<and> \<not> (\<forall> a b. divineMercy a \<longrightarrow> divineMercy b \<longrightarrow> a = b)"
  using assms by metis

lemma the_loss_of_once_possessed_charity_and_the_absence_of_a_bound_on_mercy_undercut_two_different_objections_to_repeated_pardon:
  fixes former :: "'p"
    and laterFault :: "'f"
    and hadCharity laterLeft :: "'p \<Rightarrow> bool"
    and repentedFault forgivable :: "'f \<Rightarrow> bool"
  assumes "hadCharity former"
    "laterLeft former"
    "repentedFault laterFault"
    "\<forall> f. repentedFault f \<longrightarrow> forgivable f"
  shows "\<not> (\<forall> p. hadCharity p \<longrightarrow> \<not> laterLeft p) \<and> forgivable laterFault"
proof -
  have h: "\<not> (\<forall>p. hadCharity p \<longrightarrow> \<not> laterLeft p)"
    by (rule the_charge_in_revelation_reports_former_charity_and_its_subsequent_abandonment[where formerlyHadCharity=hadCharity and laterLeftIt=laterLeft and addressee=former, OF assms(1,2)])
  from h assms(3,4) show ?thesis by blast
qed

end
