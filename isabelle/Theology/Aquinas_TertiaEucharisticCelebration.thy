theory Aquinas_TertiaEucharisticCelebration
  imports Aquinas_TertiaEucharisticParticipation
begin

lemma speaking_in_christs_person_presupposes_the_power_conferred_in_priestly_ordination:
  fixes minister :: "'e"
    and consecrates speaksForChrist ordainedPriest :: "'e \<Rightarrow> bool"
  assumes "consecrates minister"
      "(\<forall> x. consecrates x \<longrightarrow> speaksForChrist x)"
      "(\<forall> x. speaksForChrist x \<longrightarrow> ordainedPriest x)"
  shows "ordainedPriest minister"
  using assms by blast

lemma many_concelebrants_can_direct_their_acts_to_one_instant:
  fixes first second :: "'e"
    and instant :: "'f"
    and intendedInstant :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "intendedInstant first = instant"
      "intendedInstant second = instant"
  shows "first \<noteq> second \<and> intendedInstant first = intendedInstant second"
  using assms by metis

lemma emergency_contact_is_compatible_with_the_ordinary_reservation_of_distribution:
  fixes rescue :: "'e"
    and requiredToPreventLoss ordinaryDistribution mayTouch :: "'e \<Rightarrow> bool"
  assumes "requiredToPreventLoss rescue"
      "\<not> ordinaryDistribution rescue"
      "(\<forall> x. requiredToPreventLoss x \<longrightarrow> mayTouch x)"
  shows "(\<exists> x. mayTouch x \<and> \<not> ordinaryDistribution x)"
  using assms by blast

lemma the_celebrant_is_to_participate_in_the_offering_he_makes:
  fixes celebrant :: "'e"
    and consecrates offers calledToParticipate mustReceive :: "'e \<Rightarrow> bool"
  assumes "consecrates celebrant"
      "(\<forall> x. consecrates x \<longrightarrow> offers x)"
      "(\<forall> x. offers x \<longrightarrow> calledToParticipate x)"
      "(\<forall> x. calledToParticipate x \<longrightarrow> mustReceive x)"
  shows "mustReceive celebrant"
  using assms by blast

lemma a_ministers_moral_fault_does_not_remove_the_principal_agents_capacity_to_act_through_him:
  fixes priest :: "'e"
    and sinful retainsMinistry canConsecrate :: "'e \<Rightarrow> bool"
  assumes "sinful priest"
      "retainsMinistry priest"
      "(\<forall> x. retainsMinistry x \<longrightarrow> canConsecrate x)"
  shows "\<not> ((\<forall> x. sinful x \<longrightarrow> \<not> canConsecrate x))"
  using assms by blast

lemma equal_sacramental_value_can_coexist_with_unequal_personal_devotion:
  fixes first second :: "'e"
    and sacramentalValue personalDevotion :: "'e \<Rightarrow> nat"
  assumes "sacramentalValue first = sacramentalValue second"
      "personalDevotion first < personalDevotion second"
  shows "\<not> ((\<forall> x y. sacramentalValue x = sacramentalValue y \<longrightarrow> personalDevotion x = personalDevotion y))"
  using assms by (metis less_irrefl)

lemma loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power:
  fixes minister :: "'e"
    and receivedOrders separated mayExercise retainsPower :: "'e \<Rightarrow> bool"
  assumes "receivedOrders minister"
      "separated minister"
      "(\<forall> x. receivedOrders x \<longrightarrow> retainsPower x)"
      "(\<forall> x. separated x \<longrightarrow> \<not> mayExercise x)"
  shows "retainsPower minister \<and> \<not> mayExercise minister"
  using assms by blast

lemma an_indelible_character_survives_a_punitive_removal_from_office:
  fixes priest :: "'e"
    and markedBefore markedAfter holdsOfficeAfter canConsecrate :: "'e \<Rightarrow> bool"
  assumes "markedBefore priest"
      "(\<forall> x. markedBefore x \<longrightarrow> markedAfter x)"
      "\<not> holdsOfficeAfter priest"
      "(\<forall> x. markedAfter x \<longrightarrow> canConsecrate x)"
  shows "canConsecrate priest \<and> \<not> holdsOfficeAfter priest"
  using assms by blast

lemma private_suspicion_cannot_establish_the_public_prohibition_of_communion_with_a_minister:
  fixes minister :: "'e"
    and suspected publiclyCondemned forbiddenToAssist :: "'e \<Rightarrow> bool"
  assumes "suspected minister"
      "\<not> publiclyCondemned minister"
      "(\<forall> x. forbiddenToAssist x \<longrightarrow> publiclyCondemned x)"
  shows "suspected minister \<and> \<not> forbiddenToAssist minister"
  using assms by blast

lemma an_office_ordered_to_worship_precludes_a_permanent_voluntary_refusal_of_its_act:
  fixes priest :: "'e"
    and canCelebrate owesSomeCelebration resolvesNeverToCelebrate dischargesDuty :: "'e \<Rightarrow> bool"
  assumes "canCelebrate priest"
      "(\<forall> x. canCelebrate x \<longrightarrow> owesSomeCelebration x)"
      "resolvesNeverToCelebrate priest"
      "(\<forall> x. owesSomeCelebration x \<longrightarrow> resolvesNeverToCelebrate x \<longrightarrow> \<not> dischargesDuty x)"
  shows "\<not> dischargesDuty priest"
  using assms by blast

lemma representation_and_application_supply_distinct_grounds_for_sacrificial_predication:
  fixes eucharist ancientSign :: "'e"
    and representsPassion appliesItsFruit :: "'e \<Rightarrow> bool"
  assumes "representsPassion eucharist"
      "appliesItsFruit eucharist"
      "representsPassion ancientSign"
      "\<not> appliesItsFruit ancientSign"
  shows "((\<exists> x. representsPassion x \<and> appliesItsFruit x)) \<and> ((\<exists> y. representsPassion y \<and> \<not> appliesItsFruit y))"
  using assms by blast

lemma daily_celebration_can_be_grounded_in_a_daily_need_while_hour_of_day_commemorates_the_passion:
  fixes day :: "'e"
    and hour :: "'f"
    and needsRemedy fitsCelebration :: "'e \<Rightarrow> bool"
    and recallsPassion fitsSolemnHour :: "'f \<Rightarrow> bool"
  assumes "needsRemedy day"
      "(\<forall> d. needsRemedy d \<longrightarrow> fitsCelebration d)"
      "recallsPassion hour"
      "(\<forall> t. recallsPassion t \<longrightarrow> fitsSolemnHour t)"
  shows "fitsCelebration day \<and> fitsSolemnHour hour"
  using assms by blast

lemma the_consecration_of_ritual_objects_can_signify_the_sanctification_of_the_faithful:
  fixes vessel :: "'e"
    and consecratedSetApart showsReverence figuresSanctification :: "'e \<Rightarrow> bool"
  assumes "consecratedSetApart vessel"
      "(\<forall> x. consecratedSetApart x \<longrightarrow> showsReverence x)"
      "(\<forall> x. consecratedSetApart x \<longrightarrow> figuresSanctification x)"
  shows "showsReverence vessel \<and> figuresSanctification vessel"
  using assms by blast

lemma preparation_and_instruction_precede_the_celebration_in_the_order_of_the_rite:
  fixes preparation instruction celebration thanksgiving :: "nat"
  assumes "preparation < instruction"
      "instruction < celebration"
      "celebration < thanksgiving"
  shows "preparation < celebration \<and> instruction < thanksgiving"
  using assms by auto

lemma a_liturgical_action_can_signify_the_passion_without_being_another_verbal_formula:
  fixes gesture :: "'e"
    and bodilyAction verbalFormula representsPassion :: "'e \<Rightarrow> bool"
  assumes "bodilyAction gesture"
      "\<not> verbalFormula gesture"
      "representsPassion gesture"
  shows "(\<exists> x. bodilyAction x \<and> representsPassion x \<and> \<not> verbalFormula x)"
  using assms by blast

lemma prevention_and_correction_address_different_times_relative_to_a_defect:
  fixes warning defect remedy :: "nat"
  assumes "warning < defect"
      "defect < remedy"
  shows "warning < remedy \<and> warning \<noteq> remedy"
  using assms by auto

end
