theory Aquinas_SupplementEpiscopalCommission
  imports Aquinas_SupplementSignsOfThePriestlyAct
begin

lemma participating_in_the_imposition_of_hands_identifies_a_consecrator_only_if_that_action_itself_confers_the_grade:
  fixes assistant :: "'e"
    and laysOnHands confersGrade :: "'e \<Rightarrow> bool"
  assumes "laysOnHands assistant"
      "(\<forall> x. laysOnHands x \<longrightarrow> confersGrade x)"
  shows "confersGrade assistant"
  using assms by blast

lemma delivery_by_the_archdeacon_entails_ordaining_power_only_if_physical_delivery_alone_identifies_the_conferer:
  fixes archdeacon :: "'e"
    and cruet :: "'f"
    and delivers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and confersGrade :: "'e \<Rightarrow> bool"
  assumes "delivers archdeacon cruet"
      "(\<forall> x y. delivers x y \<longrightarrow> confersGrade x)"
  shows "confersGrade archdeacon"
  using assms by blast

lemma a_priest_delegated_to_confer_a_minor_grade_is_a_counterexample_to_absolute_exclusivity:
  fixes delegatedPriest :: "'e"
    and bishop confersMinor :: "'e \<Rightarrow> bool"
  assumes "confersMinor delegatedPriest"
      "\<not> bishop delegatedPriest"
  shows "\<not> ((\<forall> x. confersMinor x \<longrightarrow> bishop x))"
  using assms by blast

lemma entrusting_eucharistic_consecration_entails_ordination_only_if_authority_over_the_principal_act_includes_assigning_all_associated_offices:
  fixes priest :: "'e"
    and consecratesEucharist ordains :: "'e \<Rightarrow> bool"
  assumes "consecratesEucharist priest"
      "(\<forall> x. consecratesEucharist x \<longrightarrow> ordains x)"
  shows "ordains priest"
  using assms by blast

lemma a_bishops_power_to_consecrate_another_bishop_supports_the_priestly_case_only_under_a_distance_rule:
  fixes bishop priest deacon :: "'e"
    and mayConfer :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and degreeDistance :: "'e \<Rightarrow> 'e \<Rightarrow> nat"
  assumes "mayConfer bishop bishop"
      "degreeDistance bishop bishop < degreeDistance priest deacon"
      "(\<forall> x y u v. mayConfer x y \<longrightarrow> degreeDistance x y < degreeDistance u v \<longrightarrow> mayConfer u v)"
  shows "mayConfer priest deacon"
  using assms by blast

lemma reservation_of_sacred_vessels_yields_reservation_of_ministers_only_with_a_dignity_principle:
  fixes vessels ministers :: "'e"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and reservedToBishop :: "'e \<Rightarrow> bool"
  assumes "reservedToBishop vessels"
      "higher ministers vessels"
      "(\<forall> x y. higher x y \<longrightarrow> reservedToBishop y \<longrightarrow> reservedToBishop x)"
  shows "reservedToBishop ministers"
  using assms by blast

lemma the_comparison_with_confirmation_uses_the_greater_excellence_of_orders_in_the_argument:
  fixes orders confirmation :: "'e"
    and moreExcellent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and episcopalMinistry :: "'e \<Rightarrow> bool"
  assumes "episcopalMinistry confirmation"
      "moreExcellent orders confirmation"
      "(\<forall> x y. moreExcellent x y \<longrightarrow> episcopalMinistry y \<longrightarrow> episcopalMinistry x)"
  shows "episcopalMinistry orders"
  using assms by blast

lemma a_blessing_without_a_grade_and_consecration_to_an_office_enter_the_contrarys_a_fortiori_rule:
  fixes virginalBlessing orders :: "'e"
    and episcopal :: "'e \<Rightarrow> bool"
    and grantsGrade :: "'e \<Rightarrow> bool"
  assumes "episcopal virginalBlessing \<and> \<not> grantsGrade virginalBlessing"
      "grantsGrade orders"
      "(\<forall> x y. episcopal x \<longrightarrow> \<not> grantsGrade x \<longrightarrow> grantsGrade y \<longrightarrow> episcopal y)"
  shows "episcopal orders"
  using assms by blast

lemma the_gesture_shared_by_the_assisting_priests_can_signify_preparation_without_making_them_the_conferers_of_the_grade:
  fixes assistant :: "'e"
    and joinsHands joinsPrayerForGrace confersCharacter :: "'e \<Rightarrow> bool"
  assumes "joinsHands assistant \<and> joinsPrayerForGrace assistant"
      "\<not> confersCharacter assistant"
  shows "\<not> ((\<forall> x. joinsHands x \<longrightarrow> confersCharacter x)) \<and> joinsPrayerForGrace assistant"
  using assms by blast

lemma the_bishops_words_and_the_archdeacons_presentation_can_belong_to_distinct_agents_in_one_conferral:
  fixes bishop archdeacon :: "'e"
    and implement :: "'f"
    and presents saysConstitutiveWords :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bishop \<noteq> archdeacon"
      "presents archdeacon implement \<and> saysConstitutiveWords bishop implement"
  shows "(\<exists> x y v. x \<noteq> y \<and> presents y v \<and> saysConstitutiveWords x v)"
  using assms by blast

lemma the_historical_grant_to_a_priest_for_minor_orders_does_not_extend_to_major_orders_under_the_stated_limit:
  fixes priest :: "'e"
    and minor major :: "'f"
    and immediateToEucharist :: "'f \<Rightarrow> bool"
    and delegated :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "delegated priest minor"
      "immediateToEucharist major"
      "(\<forall> x r. delegated x r \<longrightarrow> \<not> immediateToEucharist r)"
  shows "delegated priest minor \<and> \<not> delegated priest major"
  using assms by blast

lemma greater_dignity_and_appointment_to_office_classify_the_eucharist_and_orders_in_different_respects:
  fixes eucharist orders :: "'e"
    and greater :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and installsInOffice :: "'e \<Rightarrow> bool"
  assumes "greater eucharist orders"
      "\<not> installsInOffice eucharist \<and> installsInOffice orders"
  shows "\<not> ((\<forall> x y. greater x y \<longrightarrow> installsInOffice y \<longrightarrow> installsInOffice x))"
  using assms by blast

lemma proximity_of_grades_does_not_supply_the_fullness_needed_to_confer_the_lower_office:
  fixes priest deacon :: "'e"
    and near mayConfer :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completeHierarchicalPower :: "'e \<Rightarrow> bool"
  assumes "near priest deacon"
      "\<not> completeHierarchicalPower priest"
      "(\<forall> x y. mayConfer x y \<longrightarrow> completeHierarchicalPower x)"
  shows "near priest deacon \<and> \<not> mayConfer priest deacon"
  using assms by blast

end
