theory Aquinas_SupplementContritionEfficacy
  imports Aquinas_SupplementContritionDuration
begin

lemma exclusive_principal_agency_would_exclude_a_human_disposition_only_if_all_causation_were_principal:
  fixes god human :: "'e"
    and causesPardon principallyCausesPardon :: "'e \<Rightarrow> bool"
  assumes "human \<noteq> god"
      "(\<forall> x. principallyCausesPardon x \<longrightarrow> x = god)"
      "(\<forall> x. causesPardon x \<longrightarrow> principallyCausesPardon x)"
  shows "\<not> causesPardon human"
  using assms by blast

lemma a_strict_temporal_order_would_exclude_a_virtues_act_as_cause_of_prior_remission:
  fixes remission virtue actOfVirtue :: "nat"
  assumes "remission < virtue"
      "virtue \<le> actOfVirtue"
  shows "\<not> actOfVirtue \<le> remission"
  using assms by auto

lemma the_objection_from_communion_assumes_that_unforgiven_guilt_is_its_only_possible_obstacle:
  fixes penitent :: "'e"
    and shouldRefrain guiltRemains :: "'e \<Rightarrow> bool"
  assumes "shouldRefrain penitent"
      "(\<forall> x. shouldRefrain x \<longrightarrow> guiltRemains x)"
  shows "guiltRemains penitent"
  using assms by blast

lemma the_gloss_on_the_contrite_spirit_supports_a_relation_between_contrition_and_loosing_sins:
  fixes act :: "'e"
    and contriteHeart isSacrificeOfPardon sinsLoosedIn :: "'e \<Rightarrow> bool"
  assumes "contriteHeart act"
      "(\<forall> x. contriteHeart x \<longrightarrow> isSacrificeOfPardon x)"
      "(\<forall> x. isSacrificeOfPardon x \<longrightarrow> sinsLoosedIn x)"
  shows "sinsLoosedIn act"
  using assms by blast

lemma the_contrary_arguments_second_route_opposes_disordered_love_to_sorrow_from_charity:
  fixes contrition :: "'e"
    and proceedsFromOrderedLove opposesWrongElection canUndoFault :: "'e \<Rightarrow> bool"
  assumes "proceedsFromOrderedLove contrition"
      "(\<forall> x. proceedsFromOrderedLove x \<longrightarrow> opposesWrongElection x)"
      "(\<forall> x. opposesWrongElection x \<longrightarrow> canUndoFault x)"
  shows "canUndoFault contrition"
  using assms by blast

lemma an_instrumental_or_dispositive_contribution_is_compatible_with_one_principal_forgiver:
  fixes god penitent :: "'e"
    and principal instrumentalOrDispositive :: "'e \<Rightarrow> bool"
  assumes "principal god"
      "(\<forall> x. principal x \<longrightarrow> x = god)"
      "instrumentalOrDispositive penitent"
      "penitent \<noteq> god"
  shows "principal god \<and> instrumentalOrDispositive penitent \<and> \<not> principal penitent"
  using assms by blast

lemma priority_in_one_explanatory_order_can_coexist_with_posteriority_in_another:
  fixes remission grace :: "'e"
    and recipientOrder agentOrder :: "'e \<Rightarrow> nat"
  assumes "recipientOrder remission < recipientOrder grace"
      "agentOrder grace < agentOrder remission"
  shows "\<not> ((\<forall> x y. recipientOrder x < recipientOrder y \<longrightarrow> agentOrder x < agentOrder y))"
  using assms by (metis less_asym)

lemma pardon_before_god_and_ecclesial_administration_can_have_different_conditions:
  fixes penitent :: "'e"
    and pardonedBeforeGod reconciledByMinister mayApproach :: "'e \<Rightarrow> bool"
  assumes "pardonedBeforeGod penitent"
      "\<not> reconciledByMinister penitent"
      "(\<forall> x. mayApproach x \<longrightarrow> reconciledByMinister x)"
  shows "pardonedBeforeGod penitent \<and> \<not> mayApproach penitent"
  using assms by blast

lemma the_continued_duty_of_confession_would_establish_a_remaining_debt_only_under_an_exclusive_purpose:
  fixes penitent :: "'e"
    and owesConfession remainingDebt :: "'e \<Rightarrow> bool"
  assumes "owesConfession penitent"
      "(\<forall> x. owesConfession x \<longrightarrow> remainingDebt x)"
  shows "remainingDebt penitent"
  using assms by blast

lemma the_claim_that_penalty_must_reach_the_bodily_member_requires_a_further_premise_about_interior_sorrow:
  fixes fault :: "'e"
    and bodilyParticipation reachesMember penallyDischarged :: "'e \<Rightarrow> bool"
  assumes "bodilyParticipation fault"
      "(\<forall> x. bodilyParticipation x \<longrightarrow> penallyDischarged x \<longrightarrow> reachesMember x)"
      "\<not> reachesMember fault"
  shows "\<not> penallyDischarged fault"
  using assms by blast

lemma a_finite_intensity_would_exclude_an_unlimited_effect_only_under_a_common_bound_on_efficacy:
  fixes contrition :: "'e"
    and finiteIntensity unrestrictedEfficacy :: "'e \<Rightarrow> bool"
  assumes "finiteIntensity contrition"
      "(\<forall> x. finiteIntensity x \<longrightarrow> \<not> unrestrictedEfficacy x)"
  shows "\<not> unrestrictedEfficacy contrition"
  using assms by blast

lemma the_penitent_thief_provides_a_witness_against_universal_delay_before_paradise:
  fixes thief :: "'e"
    and penitent enteredThatDay stillOwedInterveningPenalty :: "'e \<Rightarrow> bool"
  assumes "penitent thief"
      "enteredThatDay thief"
      "(\<forall> x. enteredThatDay x \<longrightarrow> \<not> stillOwedInterveningPenalty x)"
  shows "\<not> ((\<forall> x. penitent x \<longrightarrow> stillOwedInterveningPenalty x))"
  using assms by blast

lemma uncertainty_about_sufficiency_and_an_outstanding_precept_can_remain_after_a_complete_remission:
  fixes penitent :: "'e"
    and actuallyCleared knowsFullyCleared enjoinedConfession owesConfession :: "'e \<Rightarrow> bool"
  assumes "actuallyCleared penitent"
      "\<not> knowsFullyCleared penitent"
      "enjoinedConfession penitent"
      "(\<forall> x. enjoinedConfession x \<longrightarrow> owesConfession x)"
  shows "actuallyCleared penitent \<and> \<not> knowsFullyCleared penitent \<and> owesConfession penitent"
  using assms by blast

lemma interior_sorrow_can_be_expressed_in_bodily_affection:
  fixes act :: "'e"
    and originatesInHeart affectsBody :: "'e \<Rightarrow> bool"
  assumes "originatesInHeart act"
      "affectsBody act"
  shows "\<not> ((\<forall> x. originatesInHeart x \<longrightarrow> \<not> affectsBody x))"
  using assms by blast

lemma an_act_can_have_finite_intensity_and_efficacy_received_from_an_unlimited_principle:
  fixes act :: "'e"
    and finiteIntensity formedByCharity sufficientForDebt :: "'e \<Rightarrow> bool"
  assumes "finiteIntensity act"
      "formedByCharity act"
      "(\<forall> x. formedByCharity x \<longrightarrow> sufficientForDebt x)"
  shows "finiteIntensity act \<and> sufficientForDebt act"
  using assms by blast

lemma the_medical_analogy_requires_the_spiritual_remedy_to_have_a_proportionately_limited_power:
  fixes slightRepentance :: "'e"
    and meetsSmallNeed meetsGreatNeed :: "'e \<Rightarrow> bool"
  assumes "meetsSmallNeed slightRepentance"
      "(\<forall> x. meetsSmallNeed x \<longrightarrow> \<not> meetsGreatNeed x)"
  shows "\<not> meetsGreatNeed slightRepentance"
  using assms by blast

lemma a_below_threshold_grief_would_fail_if_due_contrition_were_a_condition_of_remission:
  fixes act :: "'e"
    and proportionate clearsFault :: "'e \<Rightarrow> bool"
  assumes "\<not> proportionate act"
      "(\<forall> x. clearsFault x \<longrightarrow> proportionate x)"
  shows "\<not> clearsFault act"
  using assms by blast

lemma every_genuinely_graced_contrition_excludes_unremitted_mortal_fault:
  fixes genuineContrition sanctifyingGrace :: "'e \<Rightarrow> bool"
    and retainsMortal :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. genuineContrition x \<longrightarrow> sanctifyingGrace x)"
      "(\<forall> x f. retainsMortal x f \<longrightarrow> \<not> sanctifyingGrace x)"
  shows "(\<forall> x f. genuineContrition x \<longrightarrow> \<not> retainsMortal x f)"
  using assms by blast

lemma the_infinite_source_of_spiritual_medicine_blocks_the_transfer_of_a_bodily_limit:
  fixes remedy :: "'e"
    and smallFault graveFault :: "'f"
    and effectiveFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sharesDivinePower :: "'e \<Rightarrow> bool"
  assumes "sharesDivinePower remedy"
      "(\<forall> x y. sharesDivinePower x \<longrightarrow> effectiveFor x y)"
  shows "effectiveFor remedy smallFault \<and> effectiveFor remedy graveFault"
  using assms by blast

lemma comparative_duties_within_one_person_do_not_set_a_uniform_intensity_threshold_across_people:
  fixes firstLesser firstGreater secondGreater :: "nat"
  assumes "firstLesser < firstGreater"
      "secondGreater = firstLesser"
  shows "secondGreater < firstGreater"
  using assms by simp

end
