theory Aquinas_SupplementConfessionEffects
  imports Aquinas_SupplementConfessionForm
begin

lemma the_prior_remission_of_guilt_would_exclude_confessional_agency_only_if_act_and_desire_were_unrelated:
  fixes timeBefore :: "'e"
    and hasRemission hasActualConfession :: "'e \<Rightarrow> bool"
  assumes "hasRemission timeBefore"
      "\<not> hasActualConfession timeBefore"
  shows "\<not> ((\<forall> t. hasRemission t \<longrightarrow> hasActualConfession t))"
  using assms by blast

lemma the_apparent_conversion_of_one_fault_into_another_depends_on_reading_venial_as_a_kind_of_guilt:
  fixes afterPardon :: "'e"
    and calledVenial outstandingGuilt :: "'e \<Rightarrow> bool"
  assumes "calledVenial afterPardon"
      "(\<forall> x. calledVenial x \<longrightarrow> outstandingGuilt x)"
  shows "outstandingGuilt afterPardon"
  using assms by blast

lemma the_argument_from_penance_to_confession_requires_the_part_to_share_in_the_effect_of_the_whole:
  fixes confession penance :: "'e"
    and guilt :: "'f"
    and partOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and removes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "partOf confession penance"
      "removes penance guilt"
      "(\<forall> x y z. partOf x y \<longrightarrow> removes y z \<longrightarrow> removes x z)"
  shows "removes confession guilt"
  using assms by blast

lemma a_remission_preceding_actual_confession_can_already_include_the_purpose_of_confession:
  fixes act :: "'e"
    and genuineContrition includesPurpose actualDisclosure :: "'e \<Rightarrow> bool"
  assumes "genuineContrition act"
      "(\<forall> x. genuineContrition x \<longrightarrow> includesPurpose x)"
      "\<not> actualDisclosure act"
  shows "includesPurpose act \<and> \<not> actualDisclosure act"
  using assms by blast

lemma a_pardonable_outcome_and_an_outstanding_venial_fault_are_different_respects:
  fixes formerFault :: "'e"
    and pardonedByEvent remainsUlteriorGuilt :: "'e \<Rightarrow> bool"
  assumes "pardonedByEvent formerFault"
      "\<not> remainsUlteriorGuilt formerFault"
  shows "\<not> ((\<forall> x. pardonedByEvent x \<longrightarrow> remainsUlteriorGuilt x))"
  using assms by blast

lemma exhaustion_of_penal_kinds_would_exclude_confession_only_if_each_kind_had_an_exclusive_assigned_remedy:
  fixes p :: "'e"
    and eternal temporal touchedByConfession :: "'e \<Rightarrow> bool"
  assumes "eternal p \<or> temporal p"
      "(\<forall> x. eternal x \<longrightarrow> \<not> touchedByConfession x)"
      "(\<forall> x. temporal x \<longrightarrow> \<not> touchedByConfession x)"
  shows "\<not> touchedByConfession p"
  using assms by blast

lemma a_full_substitution_of_intention_for_reception_would_make_a_later_increment_impossible:
  fixes intendedBenefit receivedBenefit :: "nat"
  assumes "intendedBenefit = receivedBenefit"
  shows "\<not> intendedBenefit < receivedBenefit"
  using assms by simp

lemma the_shame_of_disclosure_can_belong_to_the_class_of_penal_acts_that_reduce_a_debt:
  fixes confession :: "'e"
    and hasPenalElement canReduceDebt :: "'e \<Rightarrow> bool"
  assumes "hasPenalElement confession"
      "(\<forall> x. hasPenalElement x \<longrightarrow> canReduceDebt x)"
  shows "canReduceDebt confession"
  using assms by blast

lemma an_effect_received_from_another_can_increase_the_benefit_beyond_the_persons_prior_intention:
  fixes benefitOfPurpose contributionOfMinister :: "nat"
  assumes "0 < contributionOfMinister"
  shows "benefitOfPurpose < benefitOfPurpose + contributionOfMinister"
  using assms by simp

lemma two_distinct_sacraments_would_not_open_the_same_end_only_if_distinct_causes_had_disjoint_effects:
  fixes baptism confession :: "'e"
    and opensParadise :: "'e \<Rightarrow> bool"
  assumes "opensParadise baptism"
      "confession \<noteq> baptism"
      "(\<forall> x y. opensParadise x \<longrightarrow> opensParadise y \<longrightarrow> x = y)"
  shows "\<not> opensParadise confession"
  using assms by blast

lemma entry_before_an_actual_confession_rules_out_actual_performance_as_an_exceptionless_prior_condition:
  fixes dying :: "'e"
    and mayEnter hasActuallyConfessed :: "'e \<Rightarrow> bool"
  assumes "mayEnter dying"
      "\<not> hasActuallyConfessed dying"
  shows "\<not> ((\<forall> x. mayEnter x \<longrightarrow> hasActuallyConfessed x))"
  using assms by blast

lemma submission_to_the_keys_can_mediate_access_to_paradise:
  fixes penitent :: "'e"
    and confesses submitsToKeys wayOpened :: "'e \<Rightarrow> bool"
  assumes "confesses penitent"
      "(\<forall> x. confesses x \<longrightarrow> submitsToKeys x)"
      "(\<forall> x. submitsToKeys x \<longrightarrow> wayOpened x)"
  shows "wayOpened penitent"
  using assms by blast

lemma distinct_rites_can_share_efficacy_from_one_passion:
  fixes baptism penance :: "'e"
    and passion :: "'f"
    and drawsOn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "baptism \<noteq> penance"
      "drawsOn baptism passion"
      "drawsOn penance passion"
  shows "(\<exists> x y z. x \<noteq> y \<and> drawsOn x z \<and> drawsOn y z)"
  using assms by blast

lemma the_desire_of_confession_can_remove_one_obstacle_while_leaving_a_temporal_debt:
  fixes penitent :: "'e"
    and hasPurpose guiltyOfMortalFault stillOwesTemporalDebt :: "'e \<Rightarrow> bool"
  assumes "hasPurpose penitent"
      "\<not> guiltyOfMortalFault penitent"
      "stillOwesTemporalDebt penitent"
  shows "hasPurpose penitent \<and> \<not> guiltyOfMortalFault penitent \<and> stillOwesTemporalDebt penitent"
  using assms by blast

lemma a_shared_effect_is_not_exclusive_to_confession:
  fixes confession otherMeritoriousAct :: "'e"
    and givesHope :: "'e \<Rightarrow> bool"
  assumes "otherMeritoriousAct \<noteq> confession"
      "givesHope otherMeritoriousAct"
  shows "\<not> ((\<forall> x. givesHope x \<longrightarrow> x = confession))"
  using assms by blast

lemma the_argument_from_tribulation_establishes_a_route_to_hope_through_satisfaction:
  fixes work :: "'e"
    and satisfactory entailsTribulation canFosterHope :: "'e \<Rightarrow> bool"
  assumes "satisfactory work"
      "(\<forall> x. satisfactory x \<longrightarrow> entailsTribulation x)"
      "(\<forall> x. entailsTribulation x \<longrightarrow> canFosterHope x)"
  shows "canFosterHope work"
  using assms by blast

lemma the_masters_account_of_humility_and_meekness_supplies_an_intermediate_ground_of_hope:
  fixes person :: "'e"
    and confesses humbled growsMeek gainsHope :: "'e \<Rightarrow> bool"
  assumes "confesses person"
      "(\<forall> x. confesses x \<longrightarrow> humbled x \<and> growsMeek x)"
      "(\<forall> x. humbled x \<longrightarrow> growsMeek x \<longrightarrow> gainsHope x)"
  shows "gainsHope person"
  using assms by blast

lemma the_sacramental_ground_of_hope_can_be_distinguished_from_the_general_merit_of_an_act:
  fixes confession :: "'e"
    and meritorious foundedOnRedeemersGrace sacramentalGroundForHope :: "'e \<Rightarrow> bool"
  assumes "meritorious confession"
      "foundedOnRedeemersGrace confession"
      "(\<forall> x. foundedOnRedeemersGrace x \<longrightarrow> sacramentalGroundForHope x)"
  shows "meritorious confession \<and> sacramentalGroundForHope confession"
  using assms by blast

lemma tribulation_and_confession_can_give_hope_through_different_means:
  fixes suffering confession :: "'e"
    and testedVirtue keys :: "'f"
    and givesHopeThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "givesHopeThrough suffering testedVirtue"
      "givesHopeThrough confession keys"
      "testedVirtue \<noteq> keys"
  shows "(\<exists> x y. x \<noteq> y \<and> givesHopeThrough suffering x \<and> givesHopeThrough confession y)"
  using assms by blast

end
