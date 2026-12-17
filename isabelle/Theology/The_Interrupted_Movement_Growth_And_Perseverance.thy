theory The_Interrupted_Movement_Growth_And_Perseverance
  imports Charity_First_Grace_And_Intercession_For_Another
begin

lemma a_just_request_for_restoration_would_supply_previous_merit_for_it_only_if_all_just_petitions_were_claims:
  fixes restoration :: "'r"
    and rightlyAsked deserved :: "'r \<Rightarrow> bool"
  assumes "rightlyAsked restoration"
    "\<forall> r. rightlyAsked r \<longrightarrow> deserved r"
  shows "deserved restoration"
  using assms by blast

lemma a_prayer_can_be_right_in_its_end_and_rely_on_mercy_for_what_it_asks:
  fixes restoration :: "'r"
    and seeksJustice rightRequest fromMercy previouslyDue :: "'r \<Rightarrow> bool"
  assumes "seeksJustice restoration"
    "\<forall> r. seeksJustice r \<longrightarrow> rightRequest r"
    "fromMercy restoration \<and> \<not> previouslyDue restoration"
  shows "(rightRequest restoration \<and> fromMercy restoration) \<and> \<not> (\<forall> r. rightRequest r \<longrightarrow> previouslyDue r)"
  using assms by blast

lemma transfer_from_successful_intercession_for_another_to_self_restoration_requires_a_common_status_of_the_intercessor:
  fixes worker other :: "'p"
    and fittingFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "fittingFor worker other"
    "\<forall> p q. fittingFor p q \<longrightarrow> fittingFor p p"
  shows "fittingFor worker worker"
  using assms by blast

lemma when_recipient_and_intercessor_coincide_the_recipients_own_lapse_also_affects_the_intercessor:
  fixes friend fallen :: "'p"
    and impaired :: "'p \<Rightarrow> bool"
  assumes "\<not> impaired friend"
    "impaired fallen"
  shows "(\<not> impaired friend \<and> impaired fallen) \<and> friend \<noteq> fallen \<and> \<not> (impaired fallen \<and> \<not> impaired fallen)"
  using assms by metis

lemma prior_merit_for_eternal_life_would_earn_a_future_restoration_if_desert_always_transferred_to_a_later_required_condition:
  fixes glory restoration :: "'r"
    and merited :: "'r \<Rightarrow> bool"
    and thenRequires :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "merited glory"
    "thenRequires glory restoration"
    "\<forall> x y. merited x \<longrightarrow> thenRequires x y \<longrightarrow> merited y"
  shows "merited restoration"
  using assms by blast

lemma a_preceding_act_of_charity_can_truly_merit_life_although_a_subsequent_impediment_prevents_its_effect:
  fixes earlier finalAct :: "'a"
    and fromCharity meritsLife impeded yieldsReward :: "'a \<Rightarrow> bool"
    and stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "fromCharity earlier \<and> stronger earlier finalAct"
    "\<forall> a. fromCharity a \<longrightarrow> meritsLife a"
    "impeded earlier"
    "\<forall> a. impeded a \<longrightarrow> \<not> yieldsReward a"
  shows "(stronger earlier finalAct \<and> meritsLife earlier \<and> \<not> yieldsReward earlier) \<and> \<not> (\<forall> a. meritsLife a \<longrightarrow> yieldsReward a)"
  using assms by blast

lemma ezekiels_case_of_the_just_person_who_turns_away_blocks_a_claim_on_the_strength_of_works_no_longer_credited:
  fixes fallen :: "'p"
    and turnsAway meritsStillCredited restorationSecured :: "'p \<Rightarrow> bool"
  assumes "turnsAway fallen"
    "\<forall> p. turnsAway p \<longrightarrow> \<not> meritsStillCredited p"
    "\<forall> p. restorationSecured p \<longrightarrow> meritsStillCredited p"
  shows "\<not> restorationSecured fallen"
  using assms by blast

lemma a_future_lapse_interrupts_condign_merit_and_places_the_obstacle_to_congruity_in_the_same_person:
  fixes person :: "'p"
    and broken continuing strictRestoration obstacle fittingRestoration :: "'p \<Rightarrow> bool"
  assumes "broken person"
    "\<forall> p. broken p \<longrightarrow> \<not> continuing p"
    "\<forall> p. strictRestoration p \<longrightarrow> continuing p"
    "obstacle person"
    "\<forall> p. fittingRestoration p \<longrightarrow> \<not> obstacle p"
  shows "\<not> strictRestoration person \<and> \<not> fittingRestoration person"
proof -
  note strict = a_later_fall_interrupts_the_order_on_which_an_earlier_merit_depended[where a=person and interrupted=broken and continuingMotion=continuing and meritsRestoration=strictRestoration, OF assms(1-3)]
  from strict assms(4,5) show ?thesis by blast
qed

lemma matthews_already_received_reward_would_exhaust_all_reward_if_increase_were_itself_the_final_end:
  fixes increase :: "'g"
    and received finalReward furtherDue :: "'g \<Rightarrow> bool"
  assumes "received increase"
    "finalReward increase"
    "\<forall> g. received g \<longrightarrow> finalReward g \<longrightarrow> \<not> furtherDue g"
  shows "\<not> furtherDue increase"
  using assms by blast

lemma an_intermediate_reward_can_end_one_stage_and_begin_another_while_praise_sought_as_an_end_exhausts_the_claim:
  fixes increase applause :: "'g"
    and endsStage beginsNext final :: "'g \<Rightarrow> bool"
  assumes "endsStage increase \<and> beginsNext increase"
    "final applause"
    "\<forall> g. final g \<longrightarrow> \<not> beginsNext g"
  shows "(endsStage increase \<and> \<not> final increase) \<and> \<not> beginsNext applause"
  using assms by blast

lemma growth_would_exceed_the_principles_power_if_an_increase_in_quantity_were_always_an_excess_of_kind:
  fixes increase :: "'g"
    and larger exceedsPower earned :: "'g \<Rightarrow> bool"
  assumes "larger increase"
    "\<forall> g. larger g \<longrightarrow> exceedsPower g"
    "\<forall> g. earned g \<longrightarrow> \<not> exceedsPower g"
  shows "\<not> earned increase"
  using assms by blast

lemma a_trees_quantity_exceeding_the_seeds_does_not_place_the_tree_outside_the_seeds_power:
  fixes tree increase :: "'g"
    and larger withinPower :: "'g \<Rightarrow> bool"
  assumes "larger tree \<and> withinPower tree"
    "larger increase \<and> withinPower increase"
  shows "(larger increase \<and> withinPower increase) \<and> \<not> (\<forall> g. larger g \<longrightarrow> \<not> withinPower g)"
  using assms by blast

lemma the_objection_to_growth_with_every_act_uses_immediate_receipt_as_a_bridge_from_merit_to_actual_increase:
  fixes tepid :: "'a"
    and meritorious earnsGrowth growsNow :: "'a \<Rightarrow> bool"
  assumes "meritorious tepid \<and> \<not> growsNow tepid"
    "\<forall> a. earnsGrowth a \<longrightarrow> growsNow a"
  shows "\<not> (\<forall> a. meritorious a \<longrightarrow> earnsGrowth a)"
  using assms by blast

lemma meriting_growth_with_an_act_does_not_set_the_time_at_which_the_recipient_is_ready_for_the_increase:
  fixes presentAct :: "'a"
    and meritorious earnsGrowth readyNow receivesNow :: "'a \<Rightarrow> bool"
  assumes "meritorious presentAct"
    "\<forall> a. meritorious a \<longrightarrow> earnsGrowth a"
    "\<not> readyNow presentAct"
    "\<forall> a. receivesNow a \<longrightarrow> readyNow a"
  shows "(earnsGrowth presentAct \<and> \<not> receivesNow presentAct) \<and> \<not> (\<forall> a. earnsGrowth a \<longrightarrow> receivesNow a)"
  using assms by blast

lemma grace_that_can_be_increased_and_subsequently_perfected_yields_an_intermediate_reward_without_antecedent_merit_for_its_origin:
  fixes increase perfection firstGift :: "'g"
    and meritable first :: "'g \<Rightarrow> bool"
  assumes "meritable increase \<and> meritable perfection"
    "first firstGift"
    "\<forall> g. first g \<longrightarrow> \<not> meritable g"
  shows "(meritable increase \<and> meritable perfection) \<and> increase \<noteq> firstGift"
  using assms by metis

lemma the_motion_to_glory_includes_growth_on_the_way_as_well_as_the_final_goal:
  fixes growth glory :: "'g"
    and progress withinMotion meritable :: "'g \<Rightarrow> bool"
  assumes "progress growth"
    "\<forall> g. progress g \<longrightarrow> withinMotion g"
    "\<forall> g. withinMotion g \<longrightarrow> meritable g"
    "withinMotion glory"
  shows "(withinMotion growth \<and> meritable growth) \<and> meritable glory"
proof -
  note growthMerit = growth_in_grace_belongs_to_progress_toward_glory[where growth=growth and progress=progress and withinMotion=withinMotion and meritable=meritable, OF assms(1-3)]
  from growthMerit assms(1-4) show ?thesis by blast
qed

lemma the_petitions_for_perseverance_earn_it_only_if_what_is_obtained_by_prayer_is_always_earned:
  fixes perseverance :: "'g"
    and obtainedByPrayer earned :: "'g \<Rightarrow> bool"
  assumes "obtainedByPrayer perseverance"
    "\<forall> g. obtainedByPrayer g \<longrightarrow> earned g"
  shows "earned perseverance"
  using assms by blast

lemma the_tax_collectors_answered_prayer_is_a_counterexample_to_every_answered_prayer_being_earned:
  fixes pardon perseverance :: "'g"
    and obtainedByPrayer earned :: "'g \<Rightarrow> bool"
  assumes "obtainedByPrayer pardon \<and> \<not> earned pardon"
    "obtainedByPrayer perseverance"
  shows "obtainedByPrayer perseverance \<and> \<not> (\<forall> g. obtainedByPrayer g \<longrightarrow> earned g)"
  using assms by blast

lemma the_argument_from_impeccability_requires_the_rule_that_a_merited_greater_good_confers_merit_for_every_lesser_good:
  fixes stableGlory avoidance :: "'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and meritable :: "'g \<Rightarrow> bool"
  assumes "meritable stableGlory"
    "greater stableGlory avoidance"
    "\<forall> x y. greater x y \<longrightarrow> meritable x \<longrightarrow> meritable y"
  shows "meritable avoidance"
  using assms by blast

lemma stability_in_glory_and_sustaining_guidance_on_the_way_have_different_relations_to_the_meriting_movement:
  fixes glory way :: "'g"
    and goal sustaining meritable :: "'g \<Rightarrow> bool"
  assumes "goal glory \<and> sustaining way"
    "\<forall> g. goal g \<longrightarrow> meritable g"
    "\<forall> g. sustaining g \<longrightarrow> \<not> meritable g"
  shows "(meritable glory \<and> \<not> meritable way) \<and> glory \<noteq> way"
  using assms by metis

lemma the_greater_value_assigned_to_growth_does_not_transfer_merit_to_perseverance_without_a_lesser_goods_principle:
  fixes growth perseverance :: "'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and meritable :: "'g \<Rightarrow> bool"
  assumes "meritable growth"
    "greater growth perseverance"
    "\<forall> x y. greater x y \<longrightarrow> meritable x \<longrightarrow> meritable y"
  shows "meritable perseverance"
  using assms by blast

lemma a_person_who_has_done_meritorious_works_and_yet_falls_challenges_the_universal_earning_of_final_perseverance:
  fixes fallen :: "'p"
    and priorGood perseveres guaranteed :: "'p \<Rightarrow> bool"
  assumes "priorGood fallen \<and> \<not> perseveres fallen"
    "\<forall> p. guaranteed p \<longrightarrow> perseveres p"
  shows "\<not> (\<forall> p. priorGood p \<longrightarrow> guaranteed p)"
  using assms by blast

lemma the_perseverance_of_glory_can_be_merited_as_a_terminus_while_divine_protection_on_the_way_is_a_principle:
  fixes way glory :: "'g"
    and sustaining endpoint earned :: "'g \<Rightarrow> bool"
  assumes "sustaining way"
    "\<forall> g. sustaining g \<longrightarrow> \<not> endpoint g"
    "\<forall> g. earned g \<longrightarrow> endpoint g"
    "earned glory"
  shows "(\<not> earned way \<and> endpoint glory) \<and> glory \<noteq> way"
proof -
  note wayFree = perseverance_as_preserving_motion_is_a_principle_of_merit[where sustainingPrinciple=sustaining and terminusOfMerit=endpoint and earned=earned and perseverance=way, OF assms(1-3)]
  from wayFree assms(3,4) show ?thesis by metis
qed

end
