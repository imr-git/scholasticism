theory Consecration_Jurisdiction_And_Communion_Disputed
  imports Unity_And_Comparisons_Of_Gravity_Disputed Aquinas_SupplementOrdersAcrossASeparation Aquinas_TertiaEucharisticCelebration
begin

lemma augustines_observation_that_orders_are_not_repeated_on_return_supports_persistence_under_the_restoration_rule:
  fixes reconsecrated lostOrdainingPower :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> reconsecrated bishop"
    "\<forall> p. lostOrdainingPower p \<longrightarrow> reconsecrated p"
  shows "\<not> lostOrdainingPower bishop"
  using assms by (rule a_reconciled_bishop_who_is_not_consecrated_again_supports_the_persistence_of_his_power)

lemma augustines_account_of_sacramental_conferral_in_separation_yields_an_instance_of_retained_power:
  fixes separated canConfer hasSpiritualPower :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "separated minister \<and> canConfer minister"
    "\<forall> p. canConfer p \<longrightarrow> hasSpiritualPower p"
  shows "\<exists> p. separated p \<and> hasSpiritualPower p"
  using assms by blast

lemma reception_in_the_preexisting_order_supposes_a_grade_that_can_survive_separation:
  fixes receivedInFormerGrade meetsConditions retainsOrder :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "receivedInFormerGrade cleric \<and> meetsConditions cleric"
    "\<forall> p. receivedInFormerGrade p \<longrightarrow> retainsOrder p"
  shows "\<exists> p. meetsConditions p \<and> retainsOrder p"
  using assms by blast

lemma cyprians_denial_of_episcopal_power_in_separation_turns_on_what_his_term_for_power_includes:
  fixes remainsInCommunion hasPowerInCypriansSense :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> remainsInCommunion bishop"
    "\<forall> p. hasPowerInCypriansSense p \<longrightarrow> remainsInCommunion p"
  shows "\<not> hasPowerInCypriansSense bishop"
  using assms by blast

lemma one_minister_can_retain_the_sacramental_grade_while_lacking_permission_and_jurisdictional_absolution:
  fixes receivedOrders separated mayExercise retainsPower jurisdiction canAbsolve :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "receivedOrders minister"
    "separated minister"
    "\<forall> p. receivedOrders p \<longrightarrow> retainsPower p"
    "\<forall> p. separated p \<longrightarrow> \<not> mayExercise p"
    "\<not> jurisdiction minister"
    "\<forall> p. canAbsolve p \<longrightarrow> jurisdiction p"
  shows "retainsPower minister \<and> \<not> mayExercise minister \<and> \<not> canAbsolve minister"
proof -
  from assms(1-4) have grades: "retainsPower minister \<and> \<not> mayExercise minister"
    by (rule loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power)
  from assms(5,6) conjunct1[OF grades] have jurisdiction_case: "retainsPower minister \<and> \<not> canAbsolve minister"
    by (rule absolution_can_fail_for_want_of_jurisdiction_even_where_a_power_of_orders_remains)
  from grades jurisdiction_case show ?thesis by blast
qed

lemma the_objection_from_baptism_requires_the_ecclesial_exclusion_to_forbid_even_the_case_of_necessity:
  fixes receivesFromSeparated permitted :: "'a \<Rightarrow> bool"
    and baptism :: "'a"
  assumes "receivesFromSeparated baptism"
    "permitted baptism"
  shows "\<not> (\<forall> a. receivesFromSeparated a \<longrightarrow> \<not> permitted a)"
  using assms by blast

lemma the_appeal_to_ezekiel_requires_the_exclusion_to_cover_the_contact_used_to_seek_the_persons_return:
  fixes seeksReturn permitted prohibited :: "'a \<Rightarrow> bool"
    and counsel :: "'a"
  assumes "seeksReturn counsel"
    "\<forall> a. seeksReturn a \<longrightarrow> permitted a"
    "\<forall> a. prohibited a \<longrightarrow> \<not> permitted a"
  shows "\<not> prohibited counsel"
  using assms by blast

lemma the_objection_from_nahum_takes_two_responses_to_a_single_fault_as_unconditionally_exclusive:
  fixes alreadySanctioned furtherSanction :: "'f \<Rightarrow> bool"
    and schism :: "'f"
  assumes "alreadySanctioned schism"
    "\<forall> f. alreadySanctioned f \<longrightarrow> \<not> furtherSanction f"
  shows "\<not> furtherSanction schism"
  using assms by blast

lemma the_opposing_reading_of_numbers_distinguishes_shared_acts_from_the_risk_of_complicity:
  fixes risksComplicity toBeAvoided :: "'a \<Rightarrow> bool"
    and sharing :: "'a"
  assumes "risksComplicity sharing"
    "\<forall> a. risksComplicity a \<longrightarrow> toBeAvoided a"
  shows "toBeAvoided sharing"
  using assms by blast

lemma the_case_of_necessity_makes_the_baptismal_permission_an_exception_to_the_ordinary_rule:
  fixes necessity permittedFromSeparated :: "'e \<Rightarrow> bool"
    and urgent ordinary :: "'e"
  assumes "necessity urgent"
    "\<not> necessity ordinary"
    "\<forall> e. permittedFromSeparated e \<longleftrightarrow> necessity e"
  shows "permittedFromSeparated urgent \<and> \<not> permittedFromSeparated ordinary"
  using assms by blast

lemma a_restriction_on_some_forms_of_communion_can_leave_room_for_admonition_aimed_at_return:
  fixes givesRestorativeCounsel allowed excluded :: "'a \<Rightarrow> bool"
    and conversation :: "'a"
  assumes "givesRestorativeCounsel conversation"
    "\<forall> a. givesRestorativeCounsel a \<longrightarrow> allowed a"
    "\<forall> a. excluded a \<longrightarrow> \<not> allowed a"
  shows "\<exists> a. givesRestorativeCounsel a \<and> \<not> excluded a"
  using assms by blast

lemma sufficiency_of_the_first_response_excludes_an_addition_under_the_articles_medicinal_condition:
  fixes sufficient added :: "'e \<Rightarrow> bool"
    and firstMeasure :: "'e"
  assumes "sufficient firstMeasure"
    "\<forall> e. added e \<longrightarrow> \<not> sufficient e"
  shows "\<not> added firstMeasure"
  using assms by blast

end
