theory Aquinas_SupplementKeysAndRemission
  imports Aquinas_SupplementKeysAndAuthority
begin

lemma new_and_old_ministries_cannot_be_equivalent_if_one_has_an_instrumental_power_the_other_lacks:
  fixes oldMinister newMinister :: "'e"
    and canDoMoreThanDeclare :: "'e \<Rightarrow> bool"
  assumes "canDoMoreThanDeclare newMinister"
      "\<not> canDoMoreThanDeclare oldMinister"
  shows "newMinister \<noteq> oldMinister"
  using assms by metis

lemma the_minister_of_a_sacrament_ordered_to_guilt_operates_toward_that_end_on_the_ministerial_principle:
  fixes priest :: "'e"
    and penance :: "'f"
    and administers cooperatesTowardRemission :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and confersGraceAgainstGuilt :: "'f \<Rightarrow> bool"
  assumes "administers priest penance"
      "confersGraceAgainstGuilt penance"
      "(\<forall> x s. administers x s \<longrightarrow> confersGraceAgainstGuilt s \<longrightarrow> cooperatesTowardRemission x s)"
  shows "cooperatesTowardRemission priest penance"
  using assms by blast

lemma an_a_fortiori_comparison_with_baptismal_water_requires_a_shared_order_to_cleansing:
  fixes water priest :: "'e"
    and consecrationalPower :: "'e \<Rightarrow> nat"
    and servesCleansing :: "'e \<Rightarrow> bool"
  assumes "servesCleansing water"
      "consecrationalPower water \<le> consecrationalPower priest"
      "(\<forall> x y. consecrationalPower x \<le> consecrationalPower y \<longrightarrow> servesCleansing x \<longrightarrow> servesCleansing y)"
  shows "servesCleansing priest"
  using assms by blast

lemma the_masters_reservation_of_interior_cleansing_excludes_direct_remission_by_a_minister:
  fixes minister :: "'e"
    and inwardlyCleanses directlyRemits :: "'e \<Rightarrow> bool"
  assumes "\<not> inwardlyCleanses minister"
      "(\<forall> x. directlyRemits x \<longrightarrow> inwardlyCleanses x)"
  shows "\<not> directlyRemits minister"
  using assms by blast

lemma reserving_the_gift_of_the_spirit_excludes_remission_in_the_givers_own_power:
  fixes priest :: "'e"
    and givesSpirit directlyRemits :: "'e \<Rightarrow> bool"
  assumes "\<not> givesSpirit priest"
      "(\<forall> x. directlyRemits x \<longrightarrow> givesSpirit x)"
  shows "\<not> directlyRemits priest"
  using assms by blast

lemma present_signification_and_dispositive_cooperation_distinguish_the_three_accounts_of_showing:
  fixes futureSign presentSign instrumentalSign :: "'e"
    and signifiesNow disposes :: "'e \<Rightarrow> bool"
  assumes "\<not> signifiesNow futureSign"
      "signifiesNow presentSign \<and> \<not> disposes presentSign"
      "signifiesNow instrumentalSign \<and> disposes instrumentalSign"
  shows "futureSign \<noteq> presentSign \<and> futureSign \<noteq> instrumentalSign \<and> presentSign \<noteq> instrumentalSign"
  using assms by metis

lemma preparing_for_grace_and_creating_grace_are_distinct_for_baptism_and_penance:
  fixes baptism penance :: "'e"
    and disposesForGrace createsGrace :: "'e \<Rightarrow> bool"
  assumes "disposesForGrace baptism \<and> disposesForGrace penance"
      "\<not> createsGrace baptism \<and> \<not> createsGrace penance"
  shows "\<not> ((\<forall> x. disposesForGrace x \<longrightarrow> createsGrace x)) \<and> disposesForGrace penance \<and> \<not> createsGrace penance"
  using assms by blast

lemma an_outstanding_balance_disproves_total_remission_but_does_not_disprove_any_reduction:
  fixes initial remaining :: "nat"
  assumes "0 < remaining"
      "remaining < initial"
  shows "remaining \<noteq> 0 \<and> remaining \<noteq> initial"
  using assms by auto

lemma a_determination_of_justice_would_exclude_all_remission_only_if_no_just_satisfaction_could_be_applied:
  fixes debt :: "'e"
    and determinedByJustice canBeRemitted :: "'e \<Rightarrow> bool"
  assumes "determinedByJustice debt"
      "(\<forall> x. determinedByJustice x \<longrightarrow> \<not> canBeRemitted x)"
  shows "\<not> canBeRemitted debt"
  using assms by blast

lemma a_fixed_credit_no_smaller_than_the_smaller_debt_would_discharge_that_debt:
  fixes smallerDebt fixedCredit :: "nat"
  assumes "smallerDebt \<le> fixedCredit"
  shows "smallerDebt - fixedCredit = 0"
  using assms by simp

lemma two_equal_credits_can_exhaust_a_debt_that_equals_twice_the_credit:
  fixes balance credit :: "nat"
  assumes "balance = credit + credit"
  shows "(balance - credit) - credit = 0"
  using assms by simp

lemma a_power_with_corresponding_acts_of_binding_and_loosening_can_release_as_well_as_impose_a_penalty:
  fixes priest :: "'e"
    and penalty :: "'f"
    and mayBindTo mayLoosenFrom :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "mayBindTo priest penalty"
      "(\<forall> x p. mayBindTo x p \<longrightarrow> mayLoosenFrom x p)"
  shows "mayLoosenFrom priest penalty"
  using assms by blast

lemma excluding_direct_remission_of_guilt_and_eternal_penalty_leaves_temporal_penalty_if_the_three_are_exhaustive:
  fixes priest :: "'e"
    and remitsGuilt remitsEternal remitsTemporal :: "'e \<Rightarrow> bool"
  assumes "remitsGuilt priest \<or> remitsEternal priest \<or> remitsTemporal priest"
      "\<not> remitsGuilt priest \<and> \<not> remitsEternal priest"
  shows "remitsTemporal priest"
  using assms by blast

lemma positive_credit_and_a_positive_remainder_express_partial_remission_in_one_balance:
  fixes remitted residual :: "nat"
  assumes "0 < remitted"
      "0 < residual"
  shows "0 < residual \<and> residual < residual + remitted"
  using assms by simp

lemma sufficient_satisfaction_can_cover_the_applied_share_of_a_penitents_debt:
  fixes applied debt satisfaction :: "nat"
  assumes "applied \<le> debt"
      "debt \<le> satisfaction"
  shows "applied \<le> satisfaction"
  using assms by simp

lemma positive_remainders_are_compatible_with_larger_absolute_reductions_for_larger_debts:
  fixes smallShare largeShare :: "nat"
  assumes "0 < smallShare"
      "smallShare < largeShare"
  shows "smallShare < largeShare \<and> (smallShare + smallShare) - smallShare = smallShare \<and> (largeShare + largeShare) - largeShare = largeShare \<and> 0 < smallShare"
  using assms by simp

lemma a_second_increase_in_grace_can_reduce_the_remaining_impurity_and_purificatory_debt:
  fixes afterFirst afterSecond :: "'e"
    and grace remainingImpurity due :: "'e \<Rightarrow> nat"
  assumes "grace afterFirst < grace afterSecond"
      "(\<forall> x y. grace x < grace y \<longrightarrow> remainingImpurity y < remainingImpurity x)"
      "(\<forall> x y. remainingImpurity x < remainingImpurity y \<longrightarrow> due x < due y)"
  shows "due afterSecond < due afterFirst"
  using assms by blast

end
