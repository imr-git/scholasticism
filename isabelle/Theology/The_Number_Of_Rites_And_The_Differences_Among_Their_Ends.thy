theory The_Number_Of_Rites_And_The_Differences_Among_Their_Ends
  imports Intention_Faith_And_The_Moral_Object_Of_Ministry
begin

lemma one_sacrificial_source_would_force_one_sacrament_only_if_distinct_instruments_could_not_share_a_source:
  fixes a b :: "'r"
    and passion :: "'p"
    and source :: "'r \<Rightarrow> 'p"
  assumes "source a = passion"
    "source b = passion"
    "\<forall> r s. source r = source s \<longrightarrow> r = s"
  shows "a = b"
  using assms by metis

lemma two_instruments_under_one_principal_supply_a_counterexample_to_counting_instruments_by_counting_principals:
  fixes first second :: "'r"
    and god :: "'p"
    and actsThrough :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and instrumentOf :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "actsThrough god first"
    "actsThrough god second"
    "\<forall> p r. actsThrough p r \<longrightarrow> instrumentOf r p"
    "first \<noteq> second"
  shows "(instrumentOf first god \<and> instrumentOf second god) \<and> \<not> (\<forall> r s. instrumentOf r god \<longrightarrow> instrumentOf s god \<longrightarrow> r = s)"
  by (rule the_personal_minister_and_the_inanimate_sign_can_share_one_principal_without_becoming_one_instrument[where minister=first and rite=second and god=god and actsThrough=actsThrough and instrumentOf=instrumentOf, OF assms(1-4)])

lemma the_two_heads_of_guilt_and_punishment_bound_the_number_only_if_every_remedy_is_determined_by_its_general_head:
  fixes guilt penalty :: "'d"
    and remedy :: "'d \<Rightarrow> 'r"
    and cases :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. cases d \<longrightarrow> d = guilt \<or> d = penalty"
  shows "\<forall> d. cases d \<longrightarrow> remedy d = remedy guilt \<or> remedy d = remedy penalty"
  using assms by metis

lemma different_states_under_one_general_head_of_defect_can_require_different_remedial_offices:
  fixes x y :: "'d"
    and head :: "'d \<Rightarrow> 'h"
    and remedy :: "'d \<Rightarrow> 'r"
  assumes "head x = head y"
    "remedy x \<noteq> remedy y"
  shows "\<not> (\<forall> a b. head a = head b \<longrightarrow> remedy a = remedy b)"
  using assms by blast

lemma counting_three_hierarchical_actions_bounds_the_rites_only_if_each_is_specified_by_a_single_action:
  fixes riteFor :: "'a \<Rightarrow> 'r"
    and purify illumine perfect :: "'a"
    and action :: "'r \<Rightarrow> 'a"
  assumes "\<forall> r. action r = purify \<or> action r = illumine \<or> action r = perfect"
    "\<forall> r. riteFor (action r) = r"
  shows "\<forall> r. r = riteFor purify \<or> r = riteFor illumine \<or> r = riteFor perfect"
  using assms by metis

lemma one_hierarchical_action_can_belong_to_distinct_rites_under_different_conditions_of_the_recipient:
  fixes baptism penance :: "'r"
    and purifies illumines repairsAfterLapse :: "'r \<Rightarrow> bool"
  assumes "purifies baptism \<and> illumines baptism \<and> \<not> repairsAfterLapse baptism"
    "purifies penance \<and> illumines penance \<and> repairsAfterLapse penance"
  shows "(purifies baptism \<and> purifies penance) \<and> baptism \<noteq> penance"
  using assms by metis

lemma a_comparison_of_the_number_of_rites_would_exclude_a_new_type_only_if_each_new_type_had_an_earlier_counterpart:
  fixes confirmation :: "'r"
    and belongsLater hasPredecessor :: "'r \<Rightarrow> bool"
  assumes "\<not> hasPredecessor confirmation"
    "\<forall> r. belongsLater r \<longrightarrow> hasPredecessor r"
  shows "\<not> belongsLater confirmation"
  using assms by blast

lemma a_larger_earlier_number_of_rites_can_coexist_with_a_later_rite_with_no_matching_predecessor:
  fixes confirmation :: "'r"
    and earlierCount laterCount :: "nat"
    and newRite hasOlderMatch :: "'r \<Rightarrow> bool"
  assumes "laterCount < earlierCount"
    "newRite confirmation"
    "\<not> hasOlderMatch confirmation"
  shows "laterCount < earlierCount \<and> \<not> (\<forall> r. newRite r \<longrightarrow> hasOlderMatch r)"
  using assms by blast

lemma a_special_remedy_for_a_vice_would_require_a_maximum_of_gravity_if_remedies_were_assigned_by_gravity_alone:
  fixes lust :: "'v"
    and mostGrave hasSpecialRemedy :: "'v \<Rightarrow> bool"
  assumes "\<not> mostGrave lust"
    "\<forall> v. hasSpecialRemedy v \<longrightarrow> mostGrave v"
  shows "\<not> hasSpecialRemedy lust"
  using assms by blast

lemma the_remedial_reason_ascribed_to_marriage_considers_more_than_the_relative_gravity_of_an_individual_vice:
  fixes desire :: "'v"
    and touchesPropagation impedesReason fittingAid greatest :: "'v \<Rightarrow> bool"
  assumes "touchesPropagation desire \<and> impedesReason desire"
    "\<forall> v. touchesPropagation v \<longrightarrow> impedesReason v \<longrightarrow> fittingAid v"
    "\<not> greatest desire"
  shows "fittingAid desire \<and> \<not> (\<forall> v. fittingAid v \<longrightarrow> greatest v)"
  using assms by blast

lemma counting_every_sensible_consecration_as_a_sacrament_would_include_preparatory_rites:
  fixes altar :: "'r"
    and sensibleConsecration counted :: "'r \<Rightarrow> bool"
  assumes "sensibleConsecration altar"
    "\<forall> r. sensibleConsecration r \<longrightarrow> counted r"
  shows "counted altar"
  using assms by blast

lemma the_preparatory_consecration_of_an_altar_can_serve_a_sacrament_while_failing_the_criterion_for_being_one:
  fixes altar :: "'r"
    and prepares indicatesCompletion sacrament :: "'r \<Rightarrow> bool"
  assumes "prepares altar"
    "\<not> indicatesCompletion altar"
    "\<forall> r. sacrament r \<longrightarrow> indicatesCompletion r"
  shows "prepares altar \<and> \<not> sacrament altar"
  by (rule a_preparation_for_holiness_can_be_signified_without_the_completion_of_holiness_being_signified[where preparatory=altar and indicatesDisposition=prepares and indicatesCompletion=indicatesCompletion and sacrament=sacrament, OF assms(1-3)])

lemma the_continuity_of_sacrifice_would_transfer_the_older_sacramental_status_of_tithes_only_under_a_rule_common_to_both:
  fixes sacrifice tithe :: "'r"
    and olderSacrament laterSacrament :: "'r \<Rightarrow> bool"
  assumes "olderSacrament sacrifice \<and> olderSacrament tithe"
    "laterSacrament sacrifice"
    "\<forall> r s. olderSacrament r \<longrightarrow> olderSacrament s \<longrightarrow> laterSacrament r \<longrightarrow> laterSacrament s"
  shows "laterSacrament tithe"
  using assms by blast

lemma material_support_of_ministers_and_the_poor_can_continue_when_an_earlier_figural_role_of_tithes_has_ended:
  fixes earlier later :: "'s"
    and supports figures :: "'s \<Rightarrow> bool"
  assumes "supports earlier \<and> figures earlier"
    "supports later \<and> \<not> figures later"
  shows "(supports earlier \<and> supports later) \<and> \<not> (\<forall> s. supports s \<longrightarrow> figures s)"
  using assms by blast

lemma the_demand_for_an_additional_rite_for_venial_fault_needs_a_distinct_rite_for_each_class_of_fault:
  fixes venial :: "'f"
    and fault :: "'f \<Rightarrow> bool"
    and dedicated :: "'r \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "fault venial"
    "\<forall> f. fault f \<longrightarrow> (\<exists> r. dedicated r f)"
  shows "\<exists> r. dedicated r venial"
  using assms by blast

lemma remission_of_a_venial_fault_without_new_infusion_separates_its_remedy_from_the_effect_common_to_the_sacraments:
  fixes remedy :: "'r"
    and erasesVenial infuses sacrament :: "'r \<Rightarrow> bool"
  assumes "erasesVenial remedy \<and> \<not> infuses remedy"
    "\<forall> r. sacrament r \<longrightarrow> infuses r"
  shows "(erasesVenial remedy \<and> \<not> sacrament remedy) \<and> \<not> (\<forall> r. erasesVenial r \<longrightarrow> sacrament r)"
  using assms by blast

lemma seven_distinctive_offices_exhaust_the_rites_under_the_one_rite_per_office_classification:
  fixes baptism confirmation eucharist penance anointing orders marriage :: "'r"
    and office :: "'r \<Rightarrow> sacramental_office"
  assumes "office baptism = baptismOffice"
    "office confirmation = confirmationOffice"
    "office eucharist = eucharistOffice"
    "office penance = penanceOffice"
    "office anointing = anointingOffice"
    "office orders = orderOffice"
    "office marriage = marriageOffice"
    "\<forall> x y. office x = office y \<longrightarrow> x = y"
  shows "\<forall> r. r = baptism \<or> r = confirmation \<or> r = eucharist \<or> r = penance \<or> r = anointing \<or> r = orders \<or> r = marriage"
proof
  fix r
  have reconstruct: "\<And>x. office r = office x \<Longrightarrow> r = x" using assms(8) by blast
  show "r = baptism \<or> r = confirmation \<or> r = eucharist \<or> r = penance \<or> r = anointing \<or> r = orders \<or> r = marriage"
  proof (cases "office r")
    case baptismOffice
    have "r = baptism" by (rule reconstruct; simp only: baptismOffice assms(1))
    then show ?thesis by blast
  next
    case confirmationOffice
    have "r = confirmation" by (rule reconstruct; simp only: confirmationOffice assms(2))
    then show ?thesis by blast
  next
    case eucharistOffice
    have "r = eucharist" by (rule reconstruct; simp only: eucharistOffice assms(3))
    then show ?thesis by blast
  next
    case penanceOffice
    have "r = penance" by (rule reconstruct; simp only: penanceOffice assms(4))
    then show ?thesis by blast
  next
    case anointingOffice
    have "r = anointing" by (rule reconstruct; simp only: anointingOffice assms(5))
    then show ?thesis by blast
  next
    case orderOffice
    have "r = orders" by (rule reconstruct; simp only: orderOffice assms(6))
    then show ?thesis by blast
  next
    case marriageOffice
    have "r = marriage" by (rule reconstruct; simp only: marriageOffice assms(7))
    then show ?thesis by blast
  qed
qed

end
