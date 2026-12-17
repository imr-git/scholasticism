theory The_Past_Act_Its_Acceptance_And_The_Interruption_Of_Its_Fruit
  imports The_Degree_Of_Grace_And_The_Two_Dignities_After_A_Fall
begin

lemma a_finished_act_would_be_exempt_from_every_later_change_if_change_required_its_present_execution:
  fixes deed :: "'w"
    and nowOccurring mutableInItself deadened :: "'w \<Rightarrow> bool"
  assumes "\<not> nowOccurring deed"
    "\<forall> w. mutableInItself w \<longrightarrow> nowOccurring w"
    "\<forall> w. deadened w \<longrightarrow> mutableInItself w"
  shows "\<not> deadened deed"
  using assms by blast

lemma the_past_occurrence_can_cease_while_its_acceptance_and_a_later_obstacle_have_different_consequences:
  fixes deed :: "'w"
    and occurring accepted impeded rewarded :: "'w \<Rightarrow> bool"
  assumes "\<not> occurring deed \<and> accepted deed"
    "impeded deed"
    "\<forall> w. rewarded w \<longrightarrow> \<not> impeded w"
  shows "(\<not> occurring deed \<and> accepted deed) \<and> \<not> rewarded deed"
  using assms by blast

lemma the_objection_from_justice_requires_the_earlier_merit_to_secure_reward_unconditionally:
  fixes due withholds injustice :: "bool"
  assumes "due"
    "due \<longrightarrow> withholds \<longrightarrow> injustice"
    "\<not> injustice"
  shows "\<not> withholds"
  using assms by blast

lemma a_later_fault_can_lose_the_present_title_without_requiring_an_unjust_withholding_of_a_still_due_reward:
  fixes originalTitle falls presentTitle withheld unjustOnTitle :: "bool"
  assumes "originalTitle"
    "falls"
    "falls \<longrightarrow> \<not> presentTitle"
    "unjustOnTitle \<longrightarrow> presentTitle \<and> withheld"
  shows "originalTitle \<and> \<not> unjustOnTitle"
  using assms by blast

lemma the_argument_from_charitys_greater_strength_identifies_deadening_with_a_weaker_agents_overcoming_the_stronger:
  fixes stronger overcomes deadens :: "bool"
  assumes "stronger"
    "stronger \<longrightarrow> \<not> overcomes"
    "deadens \<longrightarrow> overcomes"
  shows "\<not> deadens"
  using assms by blast

lemma losing_the_fruit_of_an_earlier_work_can_be_explained_by_a_change_of_will_while_charity_retains_its_greater_strength:
  fixes turnsAway barred prevails stronger :: "bool"
  assumes "turnsAway"
    "turnsAway \<longrightarrow> barred"
    "stronger"
    "stronger \<longrightarrow> \<not> prevails"
  shows "barred \<and> \<not> prevails"
  using assms by blast

lemma ezekiels_unremembered_righteousness_can_lose_its_saving_fruit_while_its_historical_goodness_remains_true:
  fixes deed :: "'w"
    and formerlyJust rememberedForLife performed :: "'w \<Rightarrow> bool"
  assumes "formerlyJust deed"
    "\<forall> w. formerlyJust w \<longrightarrow> performed w"
    "\<not> rememberedForLife deed"
  shows "performed deed \<and> \<not> (\<forall> w. performed w \<longrightarrow> rememberedForLife w)"
  using assms by blast

lemma deadening_describes_the_loss_of_the_proper_effect_for_the_agent_while_preserving_the_charitable_origin_of_the_act:
  fixes work :: "'w"
    and inCharity obstacle :: "'w \<Rightarrow> bool"
    and subsequentFault :: "bool"
  assumes "inCharity work"
    "subsequentFault"
    "subsequentFault \<longrightarrow> obstacle work"
  shows "inCharity work \<and> \<not> meritCanBearFruit inCharity obstacle work"
  by (rule a_subsequent_obstacle_can_suspend_the_fruit_of_a_previously_meritorious_act[where work=work and formerlyInCharity=inCharity and presentObstacle=obstacle, OF assms(1)], rule mp[OF assms(3,2)])

lemma the_analogy_with_an_offense_fully_pardoned_yields_nonrevival_only_if_the_effects_of_pardon_and_interruption_are_symmetrical:
  fixes oldFaultReturns formerGoodRevives :: "bool"
  assumes "\<not> oldFaultReturns"
    "formerGoodRevives \<longrightarrow> oldFaultReturns"
  shows "\<not> formerGoodRevives"
  using assms by blast

lemma abolishing_the_ground_of_old_liability_and_removing_an_obstacle_to_accepted_merit_can_have_asymmetrical_effects:
  fixes faultOwes goodAccepted personalObstacle meritsFruit :: "bool"
  assumes "\<not> faultOwes"
    "goodAccepted"
    "\<not> personalObstacle"
    "goodAccepted \<longrightarrow> \<not> personalObstacle \<longrightarrow> meritsFruit"
  shows "\<not> faultOwes \<and> meritsFruit"
  using assms by blast

lemma the_animal_analogy_blocks_revival_under_the_extra_premise_that_both_kinds_of_death_remove_the_intrinsic_principle:
  fixes animal deed :: "'d"
    and dead lacksPrinciple canRevive :: "'d \<Rightarrow> bool"
  assumes "dead animal \<and> dead deed"
    "\<forall> d. dead d \<longrightarrow> lacksPrinciple d"
    "\<forall> d. lacksPrinciple d \<longrightarrow> \<not> canRevive d"
  shows "\<not> canRevive animal \<and> \<not> canRevive deed"
  using assms by blast

lemma an_intrinsic_principle_lost_in_animal_death_and_an_external_obstacle_in_an_agents_history_support_different_inferences:
  fixes work :: "'w"
    and origin intervening afterPardon :: "'w \<Rightarrow> bool"
  assumes "origin work"
    "intervening work"
    "\<not> afterPardon work"
  shows "\<not> meritCanBearFruit origin intervening work \<and> meritCanBearFruit origin afterPardon work"
  by (rule removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end[where work=work and formerlyInCharity=origin and earlierObstacle=intervening and laterObstacle=afterPardon, OF assms(1-3)])

lemma a_lesser_final_degree_would_exclude_the_reward_assigned_to_the_old_degree_if_the_two_rewards_were_one_and_the_same:
  fixes initial final essential :: "nat"
  assumes "final < initial"
    "essential = final"
  shows "essential \<noteq> initial"
  using assms by auto

lemma essential_reward_measured_by_final_charity_can_coexist_with_greater_joy_in_works_done_under_an_earlier_greater_charity:
  fixes earlier later :: "'w"
    and charity final essential :: "nat"
    and joy :: "'w \<Rightarrow> nat"
  assumes "final < charity"
    "essential = final"
    "joy later < joy earlier"
  shows "essential < charity \<and> joy later < joy earlier"
  using assms by simp

lemma joels_restored_abundance_supports_a_recovery_of_merit_on_the_glosss_identification_of_the_lost_fruit:
  fixes harvest merit :: "'f"
    and promised restored :: "'f \<Rightarrow> bool"
  assumes "promised harvest"
    "promised harvest \<longrightarrow> restored harvest"
    "harvest = merit"
  shows "restored merit"
  using assms by blast

lemma continued_divine_acceptance_and_removal_of_the_personal_obstacle_restore_efficacy_to_a_past_charitable_work:
  fixes work :: "'w"
    and inCharity accepted earlierObstacle laterObstacle :: "'w \<Rightarrow> bool"
    and pardon :: "bool"
  assumes "inCharity work"
    "\<forall> w. inCharity w \<longrightarrow> accepted w"
    "earlierObstacle work"
    "pardon"
    "pardon \<longrightarrow> \<not> laterObstacle work"
  shows "accepted work \<and> (\<not> meritCanBearFruit inCharity earlierObstacle work \<and> meritCanBearFruit inCharity laterObstacle work)"
proof -
  have clear: "\<not> laterObstacle work" using assms(4,5) by blast
  have h: "\<not> meritCanBearFruit inCharity earlierObstacle work \<and> meritCanBearFruit inCharity laterObstacle work" by (rule removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end[where work=work and formerlyInCharity=inCharity and earlierObstacle=earlierObstacle and laterObstacle=laterObstacle, OF assms(1,3) clear])
  from h assms(1,2) show ?thesis by blast
qed

end
