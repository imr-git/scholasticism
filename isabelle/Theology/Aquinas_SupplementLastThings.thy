theory Aquinas_SupplementLastThings
  imports Aquinas_SupplementRewards
begin

lemma the_sources_account_of_justice_allows_multiple_kinds_of_affliction:
  fixes fire cold :: "'e"
    and penalty :: "'e \<Rightarrow> bool"
  assumes "penalty fire"
      "penalty cold"
      "fire \<noteq> cold"
  shows "(\<exists> x y. penalty x \<and> penalty y \<and> x \<noteq> y)"
  using assms by blast

lemma the_worm_image_can_have_a_referent_without_a_living_animal:
  fixes remorse :: "'e"
    and afflictsConscience livingAnimal fitsWormImage :: "'e \<Rightarrow> bool"
  assumes "afflictsConscience remorse"
      "\<not> livingAnimal remorse"
      "(\<forall> x. afflictsConscience x \<longrightarrow> fitsWormImage x)"
  shows "fitsWormImage remorse \<and> \<not> livingAnimal remorse"
  using assms by blast

lemma bodily_weeping_can_be_predicated_in_one_respect_without_loss_of_fluid:
  fixes response :: "'e"
    and bodilyDistress shedsTears countsAsWeeping :: "'e \<Rightarrow> bool"
  assumes "bodilyDistress response"
      "\<not> shedsTears response"
      "(\<forall> x. bodilyDistress x \<longrightarrow> countsAsWeeping x)"
  shows "countsAsWeeping response \<and> \<not> shedsTears response"
  using assms by blast

lemma the_affective_effect_of_seeing_depends_on_the_object_seen:
  fixes threat :: "'e"
    and seen contraryToWill occasionsDistress :: "'e \<Rightarrow> bool"
  assumes "seen threat"
      "contraryToWill threat"
      "(\<forall> x. seen x \<longrightarrow> contraryToWill x \<longrightarrow> occasionsDistress x)"
  shows "occasionsDistress threat"
  using assms by blast

lemma a_literal_bodily_penalty_supplies_the_compilers_later_argument_for_corporeal_fire:
  fixes fire :: "'e"
    and directlyAfflictsBodies corporeal :: "'e \<Rightarrow> bool"
  assumes "directlyAfflictsBodies fire"
      "(\<forall> x. directlyAfflictsBodies x \<longrightarrow> corporeal x)"
  shows "corporeal fire"
  using assms by blast

lemma different_conditions_of_fueling_do_not_by_themselves_distinguish_species:
  fixes ordinary finalFire :: "'e"
    and kind :: "'e \<Rightarrow> 'f"
    and requiresFuel :: "'e \<Rightarrow> bool"
  assumes "kind ordinary = kind finalFire"
      "requiresFuel ordinary"
      "\<not> requiresFuel finalFire"
  shows "\<not> ((\<forall> x y. kind x = kind y \<longrightarrow> requiresFuel x \<longrightarrow> requiresFuel y))"
  using assms by blast

lemma a_spatial_interpretation_can_be_preferred_without_certain_knowledge:
  fixes location :: "'e"
    and preferredInterpretation certain :: "'e \<Rightarrow> bool"
  assumes "preferredInterpretation location"
      "\<not> certain location"
  shows "\<not> ((\<forall> x. preferredInterpretation x \<longrightarrow> certain x))"
  using assms by blast

lemma willing_a_particular_good_does_not_ensure_an_ordered_deliberate_will:
  fixes choice :: "'e"
    and aimsAtSomeGood orderedToFinalEnd morallyGood :: "'e \<Rightarrow> bool"
  assumes "aimsAtSomeGood choice"
      "\<not> orderedToFinalEnd choice"
      "(\<forall> x. morallyGood x \<longrightarrow> orderedToFinalEnd x)"
  shows "aimsAtSomeGood choice \<and> \<not> morallyGood choice"
  using assms by blast

lemma regret_over_a_consequence_can_leave_approval_of_the_underlying_fault:
  fixes person :: "'e"
    and regretsPenalty repudiatesFault approvesFault :: "'e \<Rightarrow> bool"
  assumes "regretsPenalty person"
      "approvesFault person"
      "(\<forall> x. approvesFault x \<longrightarrow> \<not> repudiatesFault x)"
  shows "regretsPenalty person \<and> \<not> repudiatesFault person"
  using assms by blast

lemma a_preference_for_nonbeing_can_be_conditional_on_escaping_an_evil:
  fixes person :: "'e"
    and prefersEscape prefersNonbeingAsEnd canPreferMeans :: "'e \<Rightarrow> bool"
  assumes "prefersEscape person"
      "(\<forall> x. prefersEscape x \<longrightarrow> canPreferMeans x)"
      "\<not> prefersNonbeingAsEnd person"
  shows "canPreferMeans person \<and> \<not> prefersNonbeingAsEnd person"
  using assms by blast

lemma envy_explains_why_anothers_good_can_be_apprehended_as_afflicting:
  fixes envious :: "'e"
    and seesOthersHappiness regardsItAsRival suffersFromComparison :: "'e \<Rightarrow> bool"
  assumes "seesOthersHappiness envious"
      "regardsItAsRival envious"
      "(\<forall> x. seesOthersHappiness x \<longrightarrow> regardsItAsRival x \<longrightarrow> suffersFromComparison x)"
  shows "suffersFromComparison envious"
  using assms by blast

lemma aversion_to_an_effect_does_not_entail_aversion_to_goodness_as_such:
  fixes person :: "'e"
    and hatesPunitiveEffect hatesGoodnessAsSuch :: "'e \<Rightarrow> bool"
  assumes "hatesPunitiveEffect person"
      "\<not> hatesGoodnessAsSuch person"
  shows "\<not> ((\<forall> x. hatesPunitiveEffect x \<longrightarrow> hatesGoodnessAsSuch x))"
  using assms by blast

lemma merit_or_demerit_requires_a_further_award_still_to_be_received:
  fixes finalState :: "'e"
    and furtherAward meritsAnew incursNewDemerit :: "'e \<Rightarrow> bool"
  assumes "\<not> furtherAward finalState"
      "(\<forall> x. meritsAnew x \<longrightarrow> furtherAward x)"
      "(\<forall> x. incursNewDemerit x \<longrightarrow> furtherAward x)"
  shows "\<not> meritsAnew finalState \<and> \<not> incursNewDemerit finalState"
  using assms by blast

lemma knowledge_of_a_truth_can_occasion_distress_through_a_remembered_loss:
  fixes judgmentOfLoss :: "'e"
    and recognized remembersLostPerfection causesSorrow :: "'e \<Rightarrow> bool"
  assumes "recognized judgmentOfLoss"
      "remembersLostPerfection judgmentOfLoss"
      "(\<forall> x. recognized x \<longrightarrow> remembersLostPerfection x \<longrightarrow> causesSorrow x)"
  shows "causesSorrow judgmentOfLoss"
  using assms by blast

lemma thinking_about_divine_punishment_does_not_require_seeing_divine_essence:
  fixes subject :: "'e"
    and attendsToPunishment thinksOfGod seesEssence :: "'e \<Rightarrow> bool"
  assumes "attendsToPunishment subject"
      "(\<forall> x. attendsToPunishment x \<longrightarrow> thinksOfGod x)"
      "\<not> seesEssence subject"
  shows "thinksOfGod subject \<and> \<not> seesEssence subject"
  using assms by blast

lemma awareness_that_others_are_blessed_need_not_be_a_vision_of_their_beatitude:
  fixes observer :: "'e"
    and knowsBlessedness seesBeatificObject :: "'e \<Rightarrow> bool"
  assumes "knowsBlessedness observer"
      "\<not> seesBeatificObject observer"
  shows "\<not> ((\<forall> x. knowsBlessedness x \<longrightarrow> seesBeatificObject x))"
  using assms by blast

lemma duration_of_penalty_and_intensity_of_penalty_follow_distinct_measures:
  fixes fault :: "'e"
    and persistsAfterDeath remitted penaltyEnded :: "'e \<Rightarrow> bool"
  assumes "persistsAfterDeath fault"
      "(\<forall> x. persistsAfterDeath x \<longrightarrow> \<not> remitted x)"
      "(\<forall> x. penaltyEnded x \<longrightarrow> remitted x)"
  shows "\<not> penaltyEnded fault"
  using assms by blast

lemma a_recurrent_cycle_of_final_states_conflicts_with_stable_beatitude:
  fixes blessed :: "'e"
    and finallyBlessed losesBeatitude :: "'e \<Rightarrow> bool"
  assumes "finallyBlessed blessed"
      "(\<forall> x. finallyBlessed x \<longrightarrow> \<not> losesBeatitude x)"
  shows "\<not> ((\<forall> x. finallyBlessed x \<longrightarrow> losesBeatitude x))"
  using assms by blast

lemma the_analogy_with_the_angelic_fall_depends_on_a_shared_fixity_of_choice:
  fixes person :: "'e"
    and diesWithoutCharity fixedInAversion finallyReleased :: "'e \<Rightarrow> bool"
  assumes "diesWithoutCharity person"
      "(\<forall> x. diesWithoutCharity x \<longrightarrow> fixedInAversion x)"
      "(\<forall> x. fixedInAversion x \<longrightarrow> \<not> finallyReleased x)"
  shows "\<not> finallyReleased person"
  using assms by blast

lemma profession_of_faith_does_not_supply_a_missing_condition_of_charity:
  fixes person :: "'e"
    and professesFaith charity immunityFromFinalLoss :: "'e \<Rightarrow> bool"
  assumes "professesFaith person"
      "\<not> charity person"
      "(\<forall> x. immunityFromFinalLoss x \<longrightarrow> charity x)"
  shows "professesFaith person \<and> \<not> immunityFromFinalLoss person"
  using assms by blast

lemma external_works_of_mercy_need_not_suffice_without_charity:
  fixes donor :: "'e"
    and givesAlms hasCharity attainsLife :: "'e \<Rightarrow> bool"
  assumes "givesAlms donor"
      "\<not> hasCharity donor"
      "(\<forall> x. attainsLife x \<longrightarrow> hasCharity x)"
  shows "\<not> ((\<forall> x. givesAlms x \<longrightarrow> attainsLife x))"
  using assms by blast

end
