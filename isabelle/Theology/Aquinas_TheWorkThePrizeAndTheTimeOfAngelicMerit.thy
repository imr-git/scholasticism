theory Aquinas_TheWorkThePrizeAndTheTimeOfAngelicMerit
  imports Aquinas_HeavenLightAndTheSeedOfAngelicGlory Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma an_unopposed_good_operation_fails_to_merit_only_if_merit_requires_felt_or_resisted_difficulty:
  fixes work :: "'kind"
    and good resisted meritorious :: "'kind \<Rightarrow> bool"
  assumes "good work \<and> \<not> resisted work"
    "\<forall> a. meritorious a \<longrightarrow> resisted a"
  shows "(good work \<and> \<not> meritorious work) \<and> \<not> (\<forall> a. good a \<longrightarrow> meritorious a)"
  using assms by blast

lemma excluding_merit_from_conversion_as_natural_excludes_merit_from_charity_only_if_the_two_acts_are_identified:
  fixes naturalTurn charityTurn :: "'kind"
    and byNature merits :: "'kind \<Rightarrow> bool"
  assumes "byNature naturalTurn"
    "\<forall> a. byNature a \<longrightarrow> \<not> merits a"
    "charityTurn = naturalTurn"
  shows "\<not> merits naturalTurn \<and> \<not> merits charityTurn"
  using assms by metis

lemma if_merit_is_excluded_both_before_glory_and_ever_afterward_the_temporal_dilemma_rules_it_out_everywhere:
  fixes beforeGlory afterOrAt merits hasGrace reachesHigher :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. beforeGlory t \<or> afterOrAt t"
    "\<forall> t. beforeGlory t \<longrightarrow> \<not> hasGrace t"
    "\<forall> t. merits t \<longrightarrow> hasGrace t"
    "\<forall> t. afterOrAt t \<longrightarrow> merits t \<longrightarrow> reachesHigher t"
    "\<forall> t. \<not> reachesHigher t"
  shows "\<not> (\<exists> t. merits t)"
  using assms by blast

lemma a_common_measure_in_the_city_transfers_a_condition_for_attainment_only_if_the_measure_represents_a_common_order_of_reward:
  fixes human angel :: "'person"
    and measure :: "'person \<Rightarrow> 'kind"
    and needsMerit :: "'person \<Rightarrow> bool"
  assumes "measure human = measure angel"
    "needsMerit human"
    "\<forall> x y. measure x = measure y \<longrightarrow> needsMerit x \<longrightarrow> needsMerit y"
  shows "needsMerit human \<and> needsMerit angel"
  using assms by blast

lemma a_creatures_action_can_be_ordered_to_an_end_given_by_another_although_its_power_cannot_produce_that_end:
  fixes treatment love health vision :: "'kind"
    and leads produces merits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and withinPower :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "produces treatment health"
    "leads love vision"
    "\<forall> a e. leads a e \<longrightarrow> produces a e \<or> merits a e"
    "\<forall> a e. produces a e \<longrightarrow> withinPower a e"
    "\<not> withinPower love vision"
  shows "(produces treatment health \<and> withinPower treatment health) \<and> (merits love vision \<and> \<not> produces love vision)"
  using assms by blast

lemma an_unmerited_first_gift_and_an_end_received_as_the_prize_of_a_prior_act_cannot_be_identified_under_the_same_account_of_reward:
  fixes firstGift beatitude :: "'kind"
    and prize :: "'kind \<Rightarrow> bool"
    and merits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> (\<exists> a. merits a firstGift)"
    "prize beatitude"
    "\<forall> e. prize e \<longrightarrow> (\<exists> a. merits a e)"
  shows "(\<exists> a. merits a beatitude) \<and> firstGift \<noteq> beatitude"
  using assms by metis

lemma later_ministry_can_be_later_than_an_already_given_reward_without_having_preceded_that_reward_as_its_meritorious_way:
  fixes reward simultaneousAct ministry :: "nat"
    and earnsOriginally :: "nat \<Rightarrow> bool"
  assumes "simultaneousAct = reward"
    "reward < ministry"
    "\<forall> t. earnsOriginally t \<longrightarrow> t < reward"
  shows "\<not> earnsOriginally simultaneousAct \<and> \<not> earnsOriginally ministry"
  using a_reward_given_before_later_service_is_not_temporally_earned_by_that_service[where eventTime=reward and meritTime=simultaneousAct and laterService=ministry, OF assms(1,2)] assms(3) by blast

lemma the_one_act_proposal_cannot_simultaneously_realize_both_merit_and_fruition_if_their_graced_principles_are_incompatible_at_one_stage:
  fixes before finalStage :: "'kind"
    and merits enjoys initialGrace fullGrace :: "'kind \<Rightarrow> bool"
  assumes "merits before"
    "enjoys finalStage"
    "\<forall> t. merits t \<longrightarrow> initialGrace t"
    "\<forall> t. enjoys t \<longrightarrow> fullGrace t"
    "\<forall> t. initialGrace t \<longrightarrow> \<not> fullGrace t"
  shows "(\<not> enjoys before \<and> before \<noteq> finalStage) \<and> \<not> (\<exists> t. merits t \<and> enjoys t)"
  using merit_requires_grace_before_fruition[where meriting=merits and enjoying=enjoys and initialGrace=initialGrace and perfectedGrace=fullGrace, OF assms(3,4,5)] assms(1,2) by metis

lemma an_innocent_angel_can_need_help_for_the_good_work_above_nature_without_having_any_fault_to_be_healed:
  fixes angel :: "'person"
    and vicious needsHealing attains aided difficultEnd :: "'person \<Rightarrow> bool"
  assumes "\<not> vicious angel"
    "\<forall> x. needsHealing x \<longrightarrow> vicious x"
    "attains angel"
    "\<forall> x. attains x \<longrightarrow> aided x"
    "\<forall> x. attains x \<longrightarrow> difficultEnd x"
  shows "(aided angel \<and> \<not> needsHealing angel) \<and> difficultEnd angel"
  using an_innocent_angel_can_need_assistance_without_needing_to_be_restored_from_fault[where angel=angel and vicious=vicious and needsHealing=needsHealing and attainsPerfectLove=attains and aided=aided, OF assms(1,2,3,4)] assms(3,5) by blast

lemma the_angel_can_turn_to_the_same_god_in_natural_love_and_in_charity_while_only_the_graced_conversion_merits_vision:
  fixes god :: "'person"
    and naturalTurn charityTurn :: "'kind"
    and object :: "'kind \<Rightarrow> 'person"
    and byCharity merits :: "'kind \<Rightarrow> bool"
  assumes "object naturalTurn = god \<and> object charityTurn = god"
    "\<not> byCharity naturalTurn \<and> byCharity charityTurn"
    "\<forall> a. merits a \<longleftrightarrow> byCharity a"
  shows "object naturalTurn = object charityTurn \<and> (\<not> merits naturalTurn \<and> merits charityTurn)"
  using assms by metis

lemma grace_present_before_fruition_supplies_a_time_of_merit_without_requiring_continued_merit_after_fruition:
  fixes before finalStage :: "nat"
    and graced charity merits possesses :: "nat \<Rightarrow> bool"
  assumes "before < finalStage"
    "graced before \<and> charity before"
    "\<forall> t. graced t \<longrightarrow> charity t \<longrightarrow> merits t"
    "possesses finalStage"
    "\<forall> t. possesses t \<longrightarrow> \<not> merits t"
  shows "(merits before \<and> \<not> merits finalStage) \<and> \<not> (\<forall> t. t < finalStage \<longrightarrow> \<not> graced t)"
  using assms by blast

end
