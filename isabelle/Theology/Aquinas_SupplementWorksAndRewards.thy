theory Aquinas_SupplementWorksAndRewards
  imports Aquinas_SupplementReparationAndCharity
begin

lemma reckoning_a_work_done_before_conversion_requires_retrospective_credit_on_the_objectors_reading:
  fixes workTime conversion :: "nat"
    and counted effectiveAfterConversion :: "nat \<Rightarrow> bool"
  assumes "workTime < conversion"
      "counted workTime"
      "(\<forall> t. t < conversion \<longrightarrow> counted t \<longrightarrow> effectiveAfterConversion t)"
  shows "effectiveAfterConversion workTime"
  using assms by blast

lemma baptisms_deferred_effect_extends_to_satisfaction_only_under_the_analogy_proposed:
  fixes baptism work :: "'e"
    and becomesEffective :: "'e \<Rightarrow> bool"
    and samePersistence :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "becomesEffective baptism"
      "samePersistence baptism work"
      "(\<forall> x y. samePersistence x y \<longrightarrow> becomesEffective x \<longrightarrow> becomesEffective y)"
  shows "becomesEffective work"
  using assms by blast

lemma omitting_a_second_fast_entails_prior_efficacy_only_if_every_inefficacious_fast_must_be_repeated:
  fixes fast :: "'e"
    and mustRepeat settled :: "'e \<Rightarrow> bool"
  assumes "\<not> mustRepeat fast"
      "(\<forall> x. \<not> settled x \<longrightarrow> mustRepeat x)"
  shows "\<not> \<not> settled fast"
  using assms by blast

lemma a_work_that_remains_dead_does_not_acquire_the_efficacy_reserved_to_living_works:
  fixes work :: "'e"
    and deadWhenDone livingAfterward countsAfterward :: "'e \<Rightarrow> bool"
  assumes "deadWhenDone work"
      "(\<forall> x. deadWhenDone x \<longrightarrow> \<not> livingAfterward x)"
      "(\<forall> x. countsAfterward x \<longrightarrow> livingAfterward x)"
  shows "\<not> countsAfterward work"
  using assms by blast

lemma later_charity_cannot_supply_the_original_cause_of_a_completed_work:
  fixes work :: "'e"
    and fromCharity laterSatisfactory restoredCharity :: "'e \<Rightarrow> bool"
  assumes "\<not> fromCharity work"
      "restoredCharity work"
      "(\<forall> x. laterSatisfactory x \<longrightarrow> fromCharity x)"
  shows "restoredCharity work \<and> \<not> laterSatisfactory work"
  using assms later_charity_does_not_change_the_origin_of_a_completed_work by metis

lemma a_better_present_disposition_can_warrant_a_smaller_imposed_penalty_without_retroactive_credit:
  fixes work :: "'e"
    and doneDuringSin preparesForGrace meritsDiscretion creditedAsPastSatisfaction :: "'e \<Rightarrow> bool"
  assumes "doneDuringSin work"
      "preparesForGrace work"
      "(\<forall> x. preparesForGrace x \<longrightarrow> meritsDiscretion x)"
      "(\<forall> x. doneDuringSin x \<longrightarrow> \<not> creditedAsPastSatisfaction x)"
  shows "meritsDiscretion work \<and> \<not> creditedAsPastSatisfaction work"
  using assms by blast

lemma the_persistence_of_the_baptismal_character_defeats_the_analogy_with_an_elapsed_satisfactory_act:
  fixes baptism satisfaction :: "'e"
    and leavesCharacter :: "'e \<Rightarrow> bool"
  assumes "leavesCharacter baptism"
      "\<not> leavesCharacter satisfaction"
  shows "baptism \<noteq> satisfaction \<and> \<not> ((\<forall> x y. leavesCharacter x \<longrightarrow> leavesCharacter y))"
  using assms by metis

lemma an_enduring_effect_and_an_entirely_elapsed_act_can_require_different_treatment_after_conversion:
  fixes fast prayer :: "'e"
    and leavesCost repeatAfterConversion :: "'e \<Rightarrow> bool"
  assumes "leavesCost fast"
      "\<not> leavesCost prayer"
      "(\<forall> x. leavesCost x \<longrightarrow> \<not> repeatAfterConversion x)"
      "(\<forall> x. \<not> leavesCost x \<longrightarrow> repeatAfterConversion x)"
  shows "\<not> repeatAfterConversion fast \<and> repeatAfterConversion prayer"
  using assms by blast

lemma a_universal_rule_of_punishment_yields_a_reward_rule_only_under_a_further_symmetry:
  fixes evil good punished rewarded :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. evil x \<longrightarrow> punished x)"
      "((\<forall> x. evil x \<longrightarrow> punished x)) \<longrightarrow> ((\<forall> x. good x \<longrightarrow> rewarded x))"
  shows "(\<forall> x. good x \<longrightarrow> rewarded x)"
  using assms by blast

lemma calling_human_glory_a_reward_implies_strict_merit_only_if_every_reward_entails_an_entitlement:
  fixes ostentatiousWork :: "'e"
    and receivesReward entitles :: "'e \<Rightarrow> bool"
  assumes "receivesReward ostentatiousWork"
      "(\<forall> x. receivesReward x \<longrightarrow> entitles x)"
  shows "entitles ostentatiousWork"
  using assms by blast

lemma different_dispositions_can_support_different_fitting_gifts_without_yet_proving_entitlement:
  fixes active inactive :: "'e"
    and disposition fittingGift :: "'e \<Rightarrow> nat"
  assumes "disposition inactive < disposition active"
      "(\<forall> x y. disposition x < disposition y \<longrightarrow> fittingGift x < fittingGift y)"
  shows "fittingGift inactive < fittingGift active"
  using assms by blast

lemma failure_of_worthiness_even_for_bread_rebuts_a_claim_to_every_temporal_good:
  fixes bread :: "'e"
    and temporal rightlyClaimed :: "'e \<Rightarrow> bool"
  assumes "temporal bread"
      "\<not> rightlyClaimed bread"
  shows "\<not> ((\<forall> x. temporal x \<longrightarrow> rightlyClaimed x))"
  using assms by blast

lemma the_lack_of_spiritual_life_excludes_strict_merit_on_the_contrarys_reading_of_paul:
  fixes agent :: "'e"
    and hasCharity spiritualLife canMerit :: "'e \<Rightarrow> bool"
  assumes "\<not> hasCharity agent"
      "(\<forall> x. spiritualLife x \<longrightarrow> hasCharity x)"
      "(\<forall> x. canMerit x \<longrightarrow> spiritualLife x)"
  shows "\<not> canMerit agent"
  using assms by blast

lemma a_good_work_with_no_strict_credit_and_an_evil_work_with_a_due_penalty_disprove_the_suggested_symmetry:
  fixes goodWork offense :: "'e"
    and good evil earnsReward incursPunishment :: "'e \<Rightarrow> bool"
  assumes "good goodWork"
      "\<not> earnsReward goodWork"
      "evil offense"
      "incursPunishment offense"
  shows "((\<exists> x. evil x \<and> incursPunishment x)) \<and> \<not> ((\<forall> x. good x \<longrightarrow> earnsReward x))"
  using assms by blast

lemma a_good_work_can_support_fitting_recognition_without_entitling_its_agent_to_a_reward:
  fixes work :: "'e"
    and fitting strictMerit charity :: "'e \<Rightarrow> bool"
  assumes "fitting work"
      "\<not> charity work"
      "(\<forall> x. strictMerit x \<longrightarrow> charity x)"
  shows "fitting work \<and> \<not> strictMerit work"
  using assms a_habit_of_good_acts_can_grow_without_strict_merit by metis

lemma equal_guilt_yields_equal_intensity_of_punishment_under_the_assumed_measure:
  fixes before after :: "'e"
    and guilt penalty :: "'e \<Rightarrow> nat"
  assumes "guilt before = guilt after"
      "(\<forall> x y. guilt x = guilt y \<longrightarrow> penalty x = penalty y)"
  shows "penalty before = penalty after"
  using assms by blast

lemma a_fixed_positive_reduction_repeatable_as_often_as_the_initial_finite_intensity_would_exhaust_it:
  fixes initialIntensity :: "nat"
    and positivePermanentPenalty :: "nat \<Rightarrow> bool"
  assumes "(\<forall> n. positivePermanentPenalty n \<longrightarrow> 0 < n)"
  shows "\<not> positivePermanentPenalty (initialIntensity - initialIntensity)"
  proof
    assume h: "positivePermanentPenalty (initialIntensity - initialIntensity)"
    hence zero: "positivePermanentPenalty 0" by simp
    from assms[rule_format, OF zero] show False by simp
  qed

lemma the_failure_of_suffrages_for_the_damned_reaches_lesser_works_under_a_monotonicity_assumption:
  fixes suffrage work :: "'e"
    and atLeastAsEffective :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and relieves :: "'e \<Rightarrow> bool"
  assumes "atLeastAsEffective suffrage work"
      "\<not> relieves suffrage"
      "(\<forall> x y. atLeastAsEffective x y \<longrightarrow> relieves y \<longrightarrow> relieves x)"
  shows "\<not> relieves work"
  using assms by blast

lemma excluding_full_release_from_an_augustinian_alternative_leaves_greater_tolerability:
  fixes caseAtIssue :: "'e"
    and fullRelease moreTolerable :: "'e \<Rightarrow> bool"
  assumes "fullRelease caseAtIssue \<or> moreTolerable caseAtIssue"
      "\<not> fullRelease caseAtIssue"
  shows "moreTolerable caseAtIssue"
  using assms by blast

lemma good_action_that_prevents_an_offense_prevents_the_corresponding_new_liability:
  fixes act :: "'e"
    and avoidsWrong avertsAddedDebt :: "'e \<Rightarrow> bool"
  assumes "avoidsWrong act"
      "(\<forall> x. avoidsWrong x \<longrightarrow> avertsAddedDebt x)"
  shows "avertsAddedDebt act"
  using assms by blast

end
