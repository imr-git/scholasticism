theory Aquinas_SupplementAppendices
  imports Aquinas_SupplementLastThings Inherited_Loss
begin

lemma a_remaining_debt_in_someone_destined_for_glory_requires_an_intermediate_purification:
  fixes soul :: "'e"
    and diesInCharity outstandingDebt receivedAtOnce neverPurified :: "'e \<Rightarrow> bool"
  assumes "diesInCharity soul"
      "outstandingDebt soul"
      "(\<forall> x. outstandingDebt x \<longrightarrow> \<not> receivedAtOnce x)"
      "(\<forall> x. diesInCharity x \<longrightarrow> outstandingDebt x \<longrightarrow> \<not> neverPurified x)"
  shows "\<not> receivedAtOnce soul \<and> \<not> neverPurified soul"
  using assms by blast

lemma prayer_for_releasable_deceased_points_beyond_the_two_extreme_states:
  fixes departed :: "'e"
    and needsRemission canReceive blessed damned :: "'e \<Rightarrow> bool"
  assumes "needsRemission departed"
      "canReceive departed"
      "(\<forall> x. blessed x \<longrightarrow> \<not> needsRemission x)"
      "(\<forall> x. damned x \<longrightarrow> \<not> canReceive x)"
  shows "\<not> blessed departed \<and> \<not> damned departed"
  using assms by blast

lemma an_extraordinary_location_prevents_uniqueness_under_an_ordinary_location_rule:
  fixes first second :: "'e"
    and ordinary elsewhere :: "'f"
    and assigned :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "assigned first ordinary"
      "assigned second elsewhere"
      "elsewhere \<noteq> ordinary"
  shows "((\<exists> x. assigned x ordinary)) \<and> ((\<exists> y place. assigned y place \<and> place \<noteq> ordinary))"
  using assms by blast

lemma strength_of_desire_enters_the_comparison_of_pain_due_to_delay:
  fixes present departed :: "'e"
    and desire painOfDelay :: "'e \<Rightarrow> nat"
  assumes "desire present < desire departed"
      "(\<forall> x y. desire x < desire y \<longrightarrow> painOfDelay x < painOfDelay y)"
  shows "painOfDelay present < painOfDelay departed"
  using assms by blast

lemma conditional_acceptance_of_purification_is_compatible_with_aversion_to_pain:
  fixes penalty :: "'e"
    and acceptsForEnd desiredInItself :: "'e \<Rightarrow> bool"
  assumes "acceptsForEnd penalty"
      "\<not> desiredInItself penalty"
  shows "\<not> ((\<forall> x. acceptsForEnd x \<longrightarrow> desiredInItself x))"
  using assms by blast

lemma accompaniment_is_distinct_from_causation_of_purification:
  fixes spirit :: "'e"
    and accompanies inflictsPurification :: "'e \<Rightarrow> bool"
  assumes "accompanies spirit"
      "\<not> inflictsPurification spirit"
  shows "\<not> ((\<forall> x. accompanies x \<longrightarrow> inflictsPurification x))"
  using assms by blast

lemma dying_in_grace_does_not_logically_exclude_a_remaining_venial_attachment:
  fixes person :: "'e"
    and diesInGrace venialAttachment purifiableLater :: "'e \<Rightarrow> bool"
  assumes "diesInGrace person"
      "venialAttachment person"
      "(\<forall> x. diesInGrace x \<longrightarrow> venialAttachment x \<longrightarrow> purifiableLater x)"
  shows "purifiableLater person \<and> \<not> ((\<forall> x. diesInGrace x \<longrightarrow> \<not> venialAttachment x))"
  using assms by blast

lemma full_payment_of_a_penal_debt_leaves_no_unpaid_amount:
  fixes owed paid :: "nat"
  assumes "paid = owed"
  shows "owed - paid = 0"
  using assms by simp

lemma greater_attachment_gives_a_later_release_under_the_stated_rate_principle:
  fixes first second :: "'e"
    and attachment duration :: "'e \<Rightarrow> nat"
  assumes "attachment first < attachment second"
      "(\<forall> x y. attachment x < attachment y \<longrightarrow> duration x < duration y)"
  shows "duration first < duration second"
  using assms by blast

lemma the_word_for_punishment_can_designate_loss_without_sensible_torment:
  fixes penalty :: "'e"
    and calledPunishment lossOfVision sensible :: "'e \<Rightarrow> bool"
  assumes "calledPunishment penalty"
      "lossOfVision penalty"
      "(\<forall> x. lossOfVision x \<longrightarrow> \<not> sensible x)"
  shows "calledPunishment penalty \<and> \<not> sensible penalty"
  using assms by blast

lemma the_comparison_of_voluntariness_does_not_follow_from_duration_of_penalty:
  fixes original venial :: "'e"
    and voluntaryDegree duration :: "'e \<Rightarrow> nat"
  assumes "voluntaryDegree original < voluntaryDegree venial"
      "duration venial < duration original"
  shows "\<not> ((\<forall> x y. duration x < duration y \<longrightarrow> voluntaryDegree x < voluntaryDegree y))"
  using assms by fastforce

lemma an_earthly_natural_cause_does_not_establish_a_posthumous_judicial_penalty:
  fixes child :: "'e"
    and suffersByNaturalCause liableByJudicialOrder :: "'e \<Rightarrow> bool"
  assumes "suffersByNaturalCause child"
      "\<not> liableByJudicialOrder child"
  shows "\<not> ((\<forall> x. suffersByNaturalCause x \<longrightarrow> liableByJudicialOrder x))"
  using assms by blast

lemma a_habitual_disposition_without_actual_pleasure_fails_the_proposed_basis_for_sensible_penalty:
  fixes disposition :: "'e"
    and actualPleasure incursSensiblePenalty :: "'e \<Rightarrow> bool"
  assumes "\<not> actualPleasure disposition"
      "(\<forall> x. incursSensiblePenalty x \<longrightarrow> actualPleasure x)"
  shows "\<not> incursSensiblePenalty disposition"
  using assms by blast

lemma the_mildest_penalty_cannot_be_the_gravest_on_the_same_scale:
  fixes mild gravest :: "nat"
  assumes "mild < gravest"
  shows "mild \<noteq> gravest"
  using assms by auto

lemma the_loss_case_of_an_adult_with_personal_aptitude_does_not_transfer_to_the_child:
  fixes adult child :: "'e"
    and hasPersonalAptitude :: "'e \<Rightarrow> bool"
  assumes "hasPersonalAptitude adult"
      "\<not> hasPersonalAptitude child"
  shows "\<not> ((\<forall> x y. hasPersonalAptitude x \<longrightarrow> hasPersonalAptitude y))"
  using assms by blast

lemma a_conditional_wish_does_not_supply_the_complete_volition_presupposed_by_grief:
  fixes good :: "'e"
    and wishedConditionally withinAptitude completelyWilled :: "'e \<Rightarrow> bool"
  assumes "wishedConditionally good"
      "\<not> withinAptitude good"
      "(\<forall> x. completelyWilled x \<longrightarrow> withinAptitude x)"
  shows "wishedConditionally good \<and> \<not> completelyWilled good"
  using assms by blast

lemma loss_of_a_naturally_due_good_differs_from_loss_of_a_gratuitous_end:
  fixes patrimony vision :: "'e"
    and naturallyDue :: "'e \<Rightarrow> bool"
  assumes "naturallyDue patrimony"
      "\<not> naturallyDue vision"
  shows "patrimony \<noteq> vision"
  using assms by metis

lemma the_grace_of_christ_and_the_loss_through_adam_need_not_be_equal_in_measure:
  fixes gift loss :: "nat"
  assumes "loss < gift"
  shows "gift \<noteq> loss"
  using assms by auto

lemma the_two_branches_of_interior_grief_require_distinct_unaccepted_consequences:
  fixes child :: "'e"
    and grievesAtFault grievesAtPenalty remorse opposesJustice :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. grievesAtFault x \<longrightarrow> remorse x)"
      "(\<forall> x. grievesAtPenalty x \<longrightarrow> opposesJustice x)"
      "\<not> remorse child"
      "\<not> opposesJustice child"
  shows "\<not> (grievesAtFault child \<or> grievesAtPenalty child)"
  using assms by blast

lemma unavoidable_loss_and_rectitude_supply_the_second_contrary_argument:
  fixes child :: "'e"
    and couldAvoidLoss rightReason troubledByUnavoidableLoss :: "'e \<Rightarrow> bool"
  assumes "\<not> couldAvoidLoss child"
      "rightReason child"
      "(\<forall> x. rightReason x \<longrightarrow> \<not> couldAvoidLoss x \<longrightarrow> \<not> troubledByUnavoidableLoss x)"
  shows "\<not> troubledByUnavoidableLoss child"
  using assms by blast

end
