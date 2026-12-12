theory Aquinas_SupplementCommonAndParticularGoods
  imports Aquinas_SupplementIndulgenceAndMeasure
begin

lemma some_surplus_in_each_congregation_does_not_establish_an_inexhaustible_general_stock:
  fixes localSurplus outstanding :: "nat"
  assumes "0 < localSurplus"
      "localSurplus < outstanding"
  shows "0 < localSurplus \<and> \<not> outstanding \<le> localSurplus"
  using assms by auto

lemma local_representation_can_establish_authority_over_local_goods_without_establishing_control_of_universal_goods:
  fixes prelate :: "'e"
    and representsLocal distributesLocal distributesUniversal :: "'e \<Rightarrow> bool"
  assumes "representsLocal prelate"
      "(\<forall> x. representsLocal x \<longrightarrow> distributesLocal x)"
      "\<not> distributesUniversal prelate"
  shows "distributesLocal prelate \<and> \<not> distributesUniversal prelate"
  using assms by blast

lemma the_minor_public_act_counters_a_parish_power_to_grant_only_under_an_order_of_competences:
  fixes pastor :: "'e"
    and mayCensure mayGrant :: "'e \<Rightarrow> bool"
  assumes "\<not> mayCensure pastor"
      "(\<forall> x. mayGrant x \<longrightarrow> mayCensure x)"
  shows "\<not> mayGrant pastor"
  using assms by blast

lemma exclusive_possession_of_the_priestly_key_excludes_a_nonpriest_only_if_granting_requires_that_key:
  fixes deacon :: "'e"
    and holdsOrderKey grantsIndulgence :: "'e \<Rightarrow> bool"
  assumes "\<not> holdsOrderKey deacon"
      "(\<forall> x. grantsIndulgence x \<longrightarrow> holdsOrderKey x)"
  shows "\<not> grantsIndulgence deacon"
  using assms by blast

lemma a_larger_possible_remission_does_not_imply_the_power_to_give_sacramental_absolution_without_a_common_forum_rule:
  fixes delegate :: "'e"
    and canAbsolve canGrant :: "'e \<Rightarrow> bool"
  assumes "\<not> canAbsolve delegate"
      "(\<forall> x. canGrant x \<longrightarrow> canAbsolve x)"
  shows "\<not> canGrant delegate"
  using assms by blast

lemma a_nonpriest_entrusted_with_governance_can_be_authorized_to_distribute_without_authority_to_absolve:
  fixes delegate :: "'e"
    and governs priest mayGrant mayAbsolve :: "'e \<Rightarrow> bool"
  assumes "governs delegate"
      "\<not> priest delegate"
      "(\<forall> x. governs x \<longrightarrow> mayGrant x)"
      "(\<forall> x. mayAbsolve x \<longrightarrow> priest x)"
  shows "mayGrant delegate \<and> \<not> mayAbsolve delegate"
  using assms jurisdiction_can_ground_a_grant_without_sacramental_absolution by metis

lemma the_universal_scope_of_the_stock_would_exclude_a_bishop_only_if_delegation_from_the_universal_head_were_impossible:
  fixes bishop headOfChurch :: "'e"
    and mayDistribute :: "'e \<Rightarrow> bool"
  assumes "bishop \<noteq> headOfChurch"
      "(\<forall> x. mayDistribute x \<longrightarrow> x = headOfChurch)"
  shows "\<not> mayDistribute bishop"
  using assms by blast

lemma reserving_legislation_to_one_office_does_not_resolve_who_may_act_by_another_offices_commission:
  fixes bishop :: "'e"
    and legislatesOnPenalty grantsRemission :: "'e \<Rightarrow> bool"
  assumes "\<not> legislatesOnPenalty bishop"
      "(\<forall> x. grantsRemission x \<longrightarrow> legislatesOnPenalty x)"
  shows "\<not> grantsRemission bishop"
  using assms by blast

lemma the_historical_practice_of_episcopal_grants_is_an_instance_against_blanket_exclusion:
  fixes holder :: "'e"
    and bishop makesGrant :: "'e \<Rightarrow> bool"
  assumes "bishop holder"
      "makesGrant holder"
  shows "\<not> ((\<forall> x. bishop x \<longrightarrow> \<not> makesGrant x))"
  using assms by blast

lemma the_dry_stream_analogy_would_bar_a_sinful_distributor_only_if_the_grace_distributed_were_his_own:
  fixes holder :: "'e"
    and receivesPersonalGrace distributes :: "'e \<Rightarrow> bool"
  assumes "\<not> receivesPersonalGrace holder"
      "(\<forall> x. distributes x \<longrightarrow> receivesPersonalGrace x)"
  shows "\<not> distributes holder"
  using assms by blast

lemma inability_to_receive_reaches_inability_to_give_only_if_the_conditions_on_the_two_roles_are_nested:
  fixes prelate :: "'e"
    and canReceive canGrant :: "'e \<Rightarrow> bool"
  assumes "\<not> canReceive prelate"
      "(\<forall> x. canGrant x \<longrightarrow> canReceive x)"
  shows "\<not> canGrant prelate"
  using assms by blast

lemma a_personal_fault_that_leaves_jurisdiction_intact_does_not_by_itself_exclude_a_grant:
  fixes holder :: "'e"
    and mortallyAtFault retainsAuthority mayGrant :: "'e \<Rightarrow> bool"
  assumes "mortallyAtFault holder"
      "retainsAuthority holder"
      "(\<forall> x. retainsAuthority x \<longrightarrow> mayGrant x)"
  shows "mortallyAtFault holder \<and> mayGrant holder"
  using assms by blast

lemma another_source_for_the_distributed_good_undercuts_the_dry_stream_analogy:
  fixes holder :: "'e"
    and commonStock personalStock :: "'f"
    and drawsFrom :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "drawsFrom holder commonStock"
      "\<not> drawsFrom holder personalStock"
  shows "commonStock \<noteq> personalStock"
  using assms by metis

lemma giving_and_receiving_can_reverse_order_when_measured_by_authority_and_by_personal_benefit:
  fixes giving receiving :: "'e"
    and authority benefit :: "'e \<Rightarrow> nat"
  assumes "authority receiving < authority giving"
      "benefit giving < benefit receiving"
  shows "\<not> ((\<forall> x y. authority x < authority y \<longrightarrow> benefit x \<le> benefit y))"
  using assms by fastforce

end
