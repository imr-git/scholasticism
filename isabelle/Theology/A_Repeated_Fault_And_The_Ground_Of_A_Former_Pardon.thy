theory A_Repeated_Fault_And_The_Ground_Of_A_Former_Pardon
  imports Lombard_Forgiven_Sins_And_Anointing_Arguments The_Practices_Of_Daily_Penance_And_The_Scope_Of_Ritual_Cleansing
begin

lemma the_unmerciful_servants_second_summons_supports_literal_return_under_the_first_reading_reported_by_lombard:
  fixes servantsDebt :: "'d"
    and formerlyRemitted recalled :: "'d \<Rightarrow> bool"
    and refusesMercy :: "bool"
  assumes "formerlyRemitted servantsDebt"
    "refusesMercy"
    "\<forall> d. formerlyRemitted d \<longrightarrow> refusesMercy \<longrightarrow> recalled d"
  shows "(\<exists> d. formerlyRemitted d \<and> recalled d) \<and> \<not> (\<forall> d. formerlyRemitted d \<longrightarrow> \<not> recalled d)"
  by (rule the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading[where servantsDebt=servantsDebt and formerlyRemitted=formerlyRemitted and recalled=recalled and refusesMercy=refusesMercy, OF assms(1-3)])

lemma sameness_in_the_kind_of_eternal_loss_does_not_identify_the_old_and_new_offenses_as_its_ground:
  fixes old recent :: "'f"
    and kind :: "'f \<Rightarrow> nat"
    and chargedNow :: "'f \<Rightarrow> bool"
  assumes "old \<noteq> recent"
    "kind old = kind recent"
    "\<not> chargedNow old \<and> chargedNow recent"
  shows "(kind old = kind recent \<and> \<not> chargedNow old \<and> chargedNow recent) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> x = y)"
proof -
  have h: "\<not> (\<forall>x y. kind x = kind y \<longrightarrow> x = y)" by (rule a_later_equal_liability_does_not_by_itself_identify_the_fault_for_which_it_is_owed[where old=old and ingratitude=recent and liability=kind, OF assms(1,2)])
  from h assms(2,3) show ?thesis by blast
qed

lemma the_empty_house_can_witness_oppression_after_an_apparent_recovery_without_already_identifying_its_causal_origin:
  fixes person :: "'p"
    and thoughtClear negligent exposed oppressed :: "'p \<Rightarrow> bool"
  assumes "thoughtClear person \<and> negligent person"
    "\<forall> p. negligent p \<longrightarrow> exposed p"
    "\<forall> p. exposed p \<longrightarrow> oppressed p"
  shows "thoughtClear person \<and> oppressed person"
  using assms by blast

lemma bedes_unguarded_house_can_represent_a_fresh_offense_after_baptism_without_reinstating_the_ground_of_a_past_debt:
  fixes unguarded :: "'p"
    and baptized careless seized vulnerable fallen oldReimputed :: "'p \<Rightarrow> bool"
  assumes "baptized unguarded"
    "careless unguarded"
    "seized unguarded"
    "\<forall> p. careless p \<longrightarrow> vulnerable p"
    "\<forall> p. baptized p \<longrightarrow> seized p \<longrightarrow> fallen p"
    "\<not> oldReimputed unguarded"
  shows "(vulnerable unguarded \<and> fallen unguarded \<and> \<not> oldReimputed unguarded) \<and> \<not> (\<forall> p. baptized p \<longrightarrow> \<not> fallen p)"
proof -
  have h: "(vulnerable unguarded \<and> fallen unguarded) \<and> \<not> (\<forall>p. baptized p \<longrightarrow> \<not> fallen p)" by (rule bedes_warning_about_the_empty_house_supplies_a_risk_of_moral_relapse_without_identifying_the_old_debt[where unguarded=unguarded and baptized=baptized and careless=careless and seized=seized and vulnerable=vulnerable and fallen=fallen, OF assms(1-5)])
  from h assms(6) show ?thesis by blast
qed

lemma the_classification_of_penance_under_justice_brings_it_within_the_scope_of_ezekiels_warning_on_former_just_works:
  fixes penance :: "'a"
    and redresses reckons justice counted :: "'a \<Rightarrow> bool"
  assumes "redresses penance"
    "\<forall> a. redresses a \<longrightarrow> reckons a"
    "\<forall> a. reckons a \<longrightarrow> justice a"
    "\<forall> a. justice a \<longrightarrow> \<not> counted a"
  shows "justice penance \<and> \<not> counted penance"
proof -
  have h: "justice penance" by (rule a_penitents_voluntary_requital_of_the_fault_can_fall_under_the_general_heading_of_justice[where act=penance and redressesOwnFault=redresses and reckonsInjury=reckons and justice=justice, OF assms(1-3)])
  from h assms(4) show ?thesis by blast
qed

lemma losing_the_meritorious_fruit_of_a_prior_restitution_does_not_make_its_already_repaid_debt_unpaid:
  fixes payment :: "'a"
    and paid recordedForReward unpaid :: "'a \<Rightarrow> bool"
  assumes "paid payment"
    "\<not> recordedForReward payment"
    "\<forall> a. paid a \<longrightarrow> \<not> unpaid a"
  shows "(\<not> recordedForReward payment \<and> \<not> unpaid payment) \<and> \<not> (\<forall> a. \<not> recordedForReward a \<longrightarrow> unpaid a)"
  using assms by blast

lemma the_image_of_a_removed_cover_suggests_redisclosure_if_the_effect_on_every_old_act_depends_on_an_ever_present_cover:
  fixes past :: "'f"
    and covered :: "'f \<Rightarrow> bool"
    and currentGrace :: "bool"
  assumes "\<not> currentGrace"
    "\<forall> f. covered f \<longrightarrow> currentGrace"
  shows "\<not> covered past"
  using assms by blast

lemma continued_historical_existence_of_the_past_act_is_compatible_with_permanent_exclusion_of_that_act_as_a_ground_of_liability:
  fixes past :: "'f"
    and occurred covered charged :: "'f \<Rightarrow> bool"
  assumes "occurred past"
    "covered past"
    "\<forall> f. covered f \<longrightarrow> \<not> charged f"
  shows "(occurred past \<and> \<not> charged past) \<and> \<not> (\<forall> f. occurred f \<longrightarrow> charged f)"
  using assms by blast

lemma the_irrevocability_of_the_divine_gift_excludes_reversal_by_the_giver_of_the_previous_pardon:
  fixes pardon :: "'g"
    and divineGift revokedByGiver :: "'g \<Rightarrow> bool"
  assumes "divineGift pardon"
    "\<forall> g. divineGift g \<longrightarrow> \<not> revokedByGiver g"
  shows "\<not> revokedByGiver pardon"
  using assms by blast

lemma prosper_distinguishes_final_loss_for_later_offenses_from_condemnation_for_original_fault_already_remitted:
  fixes original lastFault :: "'f"
    and pardonedAtBaptism groundOfLastLoss :: "'f \<Rightarrow> bool"
  assumes "pardonedAtBaptism original"
    "\<forall> f. pardonedAtBaptism f \<longrightarrow> \<not> groundOfLastLoss f"
    "groundOfLastLoss lastFault"
  shows "(\<not> groundOfLastLoss original \<and> groundOfLastLoss lastFault) \<and> original \<noteq> lastFault"
  using assms by blast

lemma an_efficacious_pardon_before_a_later_fall_refutes_the_view_that_no_future_fall_was_a_necessary_condition_of_that_pardon:
  fixes person :: "'p"
    and sufficientGrace historicalPardon laterFalls incursDebt :: "'p \<Rightarrow> bool"
  assumes "sufficientGrace person"
    "\<forall> p. sufficientGrace p \<longrightarrow> historicalPardon p"
    "laterFalls person"
    "\<forall> p. historicalPardon p \<longrightarrow> laterFalls p \<longrightarrow> incursDebt p"
  shows "(historicalPardon person \<and> incursDebt person) \<and> \<not> (\<forall> p. historicalPardon p \<longrightarrow> \<not> laterFalls p)"
  using assms by blast

end
