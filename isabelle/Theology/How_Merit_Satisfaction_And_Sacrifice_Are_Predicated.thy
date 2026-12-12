theory How_Merit_Satisfaction_And_Sacrifice_Are_Predicated
  imports Sacrifice_And_Signs Aquinas_TertiaRedemption The_Distinct_Agents_And_Epistemic_Conditions_In_The_Accounts
begin

lemma absence_of_an_interior_principle_would_preclude_meriting_what_is_undergone:
  fixes passion :: "'e"
    and hasInteriorOrigin merits :: "'e \<Rightarrow> bool"
  assumes "\<not> hasInteriorOrigin passion"
    "\<forall> e. merits e \<longrightarrow> hasInteriorOrigin e"
  shows "\<not> merits passion"
  using assms by blast

lemma an_externally_originating_suffering_can_be_endured_by_an_act_originating_within:
  fixes passion :: "'e"
    and receivedFromWithout willinglyAccepted innerEndurance :: "'e \<Rightarrow> bool"
  assumes "receivedFromWithout passion"
    "willinglyAccepted passion"
    "\<forall> e. willinglyAccepted e \<longrightarrow> innerEndurance e"
  shows "(receivedFromWithout passion \<and> innerEndurance passion) \<and> \<not> (\<forall> e. receivedFromWithout e \<longrightarrow> \<not> innerEndurance e)"
  using assms by blast

lemma the_objection_about_prior_merit_requires_a_prohibition_on_two_grounds_of_the_same_benefit:
  fixes first later :: "'t"
    and salvation :: "'g"
    and merits :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "merits first salvation"
    "first \<noteq> later"
    "\<forall> a b g. merits a g \<longrightarrow> merits b g \<longrightarrow> a = b"
  shows "\<not> merits later salvation"
  using assms by blast

lemma an_earlier_merit_and_a_later_removal_of_an_obstacle_can_both_enter_one_benefit:
  fixes first later :: "'t"
    and merited blocked received :: "'t \<Rightarrow> bool"
  assumes "merited first"
    "blocked first"
    "\<forall> t. received t \<longrightarrow> \<not> blocked t"
    "merited later"
    "\<not> blocked later"
    "\<forall> t. merited t \<longrightarrow> \<not> blocked t \<longrightarrow> received t"
  shows "(merited first \<and> \<not> received first) \<and> received later"
  using assms by blast

lemma unchanged_charity_would_preclude_every_new_effect_if_degree_alone_determined_the_range_of_effects:
  fixes first later :: "'t"
    and charity :: "'t \<Rightarrow> nat"
    and achieves :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "charity first = charity later"
    "\<forall> a b g. charity a = charity b \<longrightarrow> (achieves a g \<longleftrightarrow> achieves b g)"
  shows "\<forall> g. achieves later g \<longrightarrow> achieves first g"
  using assms by blast

lemma the_effect_of_a_later_kind_of_work_can_differ_without_an_increase_of_charity:
  fixes first passion :: "'t"
    and reward fruit :: "'g"
    and acts charity :: "'t \<Rightarrow> nat"
    and grounds brings :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "acts first < acts passion"
    "charity first = charity passion"
    "grounds first reward"
    "grounds passion reward"
    "brings passion fruit \<and> \<not> brings first fruit"
  shows "(\<exists> a b. a \<noteq> b \<and> grounds a reward \<and> grounds b reward) \<and> (brings passion fruit \<and> \<not> brings first fruit) \<and> charity first = charity passion"
proof -
  have earlier: "(\<exists> a b. a \<noteq> b \<and> grounds a reward \<and> grounds b reward) \<and> \<not> (\<forall> a b. acts a < acts b \<longrightarrow> charity a < charity b)" by (rule one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent[where first=first and passion=passion and immortality=reward and acts=acts and charity=charity and grounds=grounds, OF assms(1-4)])
  with assms(2,5) show ?thesis by blast
qed

lemma augustines_merit_of_humility_can_be_referred_to_the_glory_of_the_head_and_also_to_his_members:
  fixes christ member :: "'p"
    and glory salvation :: "'g"
    and achieves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "achieves christ glory"
    "achieves member salvation"
    "glory \<noteq> salvation"
  shows "(\<exists> p q x y. achieves p x \<and> achieves q y \<and> x \<noteq> y) \<and> \<not> (\<forall> p q x y. achieves p x \<longrightarrow> achieves q y \<longrightarrow> x = y)"
  by (rule the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects[where christ=christ and member=member and impassibility=glory and redemption=salvation and obtainsByPassion=achieves, OF assms(1-3)])

lemma extending_the_same_agent_requirement_from_contrition_to_satisfaction_would_exclude_satisfaction_by_the_sinless:
  fixes christ :: "'p"
    and sins satisfies :: "'p \<Rightarrow> bool"
  assumes "\<not> sins christ"
    "\<forall> p. satisfies p \<longrightarrow> sins p"
  shows "\<not> satisfies christ"
  using assms by blast

lemma the_acts_of_the_head_can_benefit_members_without_making_the_head_the_offender:
  fixes head member :: "'p"
    and united satisfiesFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and consentsToOwnFault :: "'p \<Rightarrow> bool"
  assumes "united head member"
    "\<forall> p q. united p q \<longrightarrow> satisfiesFor p q"
    "head \<noteq> member"
    "\<not> consentsToOwnFault head"
  shows "(satisfiesFor head member \<and> \<not> consentsToOwnFault head) \<and> \<not> (\<forall> p q. satisfiesFor p q \<longrightarrow> p = q)"
  using assms by blast

lemma a_greater_offense_could_not_be_satisfaction_if_the_act_of_offense_and_the_offering_were_the_same_in_respect:
  fixes action :: "'e"
    and graverOffense compensates :: "'e \<Rightarrow> bool"
  assumes "graverOffense action"
    "\<forall> e. graverOffense e \<longrightarrow> \<not> compensates e"
  shows "\<not> compensates action"
  using assms by blast

lemma the_surplus_of_the_offering_over_the_offense_includes_the_offense_of_those_involved:
  fixes offering allOffenses oneOffense :: "nat"
  assumes "allOffenses < offering"
    "oneOffense \<le> allOffenses"
  shows "oneOffense \<le> offering \<and> offering \<noteq> allOffenses"
proof -
  have total: "allOffenses \<le> offering \<and> offering \<noteq> allOffenses" by (rule an_offering_in_excess_of_the_debt_is_at_least_sufficient_for_satisfaction[where gift=offering and offense=allOffenses, OF assms(1)])
  with assms(2) show ?thesis by auto
qed

lemma ranking_soul_above_flesh_would_settle_satisfaction_only_if_the_natural_rank_alone_measured_the_gift:
  fixes flesh soul :: "'n"
    and lower :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and adequate :: "'n \<Rightarrow> bool"
  assumes "lower flesh soul"
    "\<forall> a b. lower a b \<longrightarrow> \<not> adequate a"
  shows "\<not> adequate flesh"
  using assms by blast

lemma what_is_predicated_as_gods_flesh_has_a_personal_reference_even_where_the_suffering_is_human:
  fixes flesh :: "'n"
    and human belongsToWord hasPersonalDignity :: "'n \<Rightarrow> bool"
  assumes "human flesh"
    "belongsToWord flesh"
    "\<forall> n. belongsToWord n \<longrightarrow> hasPersonalDignity n"
  shows "(human flesh \<and> hasPersonalDignity flesh) \<and> \<not> (\<forall> n. human n \<longrightarrow> \<not> hasPersonalDignity n)"
  using assms by blast

lemma the_psalms_speaker_may_make_restitution_for_something_he_did_not_take:
  fixes speaker :: "'p"
    and took repaid satisfied :: "'p \<Rightarrow> bool"
  assumes "\<not> took speaker \<and> repaid speaker"
    "\<forall> p. repaid p \<longrightarrow> satisfied p"
  shows "(satisfied speaker \<and> \<not> took speaker) \<and> \<not> (\<forall> p. satisfied p \<longrightarrow> took p)"
  using assms by blast

lemma the_prohibition_of_a_feature_of_earlier_offerings_challenges_antitype_identity_only_if_every_feature_must_match:
  fixes humanFlesh :: "'f"
    and presentInType presentInFulfillment :: "'f \<Rightarrow> bool"
  assumes "\<not> presentInType humanFlesh"
    "\<forall> f. presentInFulfillment f \<longrightarrow> presentInType f"
  shows "\<not> presentInFulfillment humanFlesh"
  using assms by blast

lemma animal_flesh_can_figure_the_offering_under_a_shared_feature_while_the_fulfillment_exceeds_it_in_another:
  fixes flesh humanNature :: "'f"
    and figure fulfillment :: "'f \<Rightarrow> bool"
  assumes "figure flesh \<and> \<not> figure humanNature"
    "fulfillment flesh \<and> fulfillment humanNature"
  shows "(\<exists> f. figure f \<and> fulfillment f) \<and> \<not> (\<forall> f. fulfillment f \<longrightarrow> figure f)"
  using assms by blast

lemma treating_sign_and_signified_as_mutually_exclusive_would_disqualify_a_fulfilled_figure_from_being_a_sign:
  fixes passion :: "'e"
    and signified signifies sacrifice :: "'e \<Rightarrow> bool"
  assumes "signified passion"
    "\<forall> e. signified e \<longrightarrow> \<not> signifies e"
    "\<forall> e. sacrifice e \<longrightarrow> signifies e"
  shows "\<not> sacrifice passion"
  using assms by blast

lemma a_sacrifice_can_be_the_referent_of_one_sign_and_itself_a_sign_for_another_referent:
  fixes early passion conduct :: "'e"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies early passion"
    "signifies passion conduct"
    "early \<noteq> conduct"
  shows "(\<exists> e. signifies early e \<and> signifies e conduct) \<and> \<not> (\<forall> a b c. signifies a b \<longrightarrow> signifies b c \<longrightarrow> a = c)"
  using assms by blast

lemma calling_every_external_agent_an_offerer_would_transfer_the_classification_of_their_actions_to_the_offering:
  fixes agent :: "'p"
    and performsSacred offers :: "'p \<Rightarrow> bool"
  assumes "\<not> performsSacred agent"
    "\<forall> p. offers p \<longrightarrow> performsSacred p"
  shows "\<not> offers agent"
  using assms by blast

lemma the_charitable_offerer_can_be_identified_while_the_wrong_of_another_agent_is_separately_attributed:
  fixes christ other :: "'p"
    and offersFromLove :: "'p \<Rightarrow> bool"
    and commitsWrong :: "'p \<Rightarrow> bool"
  assumes "offersFromLove christ"
    "commitsWrong other \<and> \<not> offersFromLove other"
  shows "(offersFromLove christ \<and> commitsWrong other) \<and> christ \<noteq> other"
  using assms by metis

lemma the_grammar_of_ephesians_makes_the_giver_himself_the_gift_and_identifies_the_recipient:
  fixes christ father :: "'p"
    and offers :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "offers christ christ father"
  shows "\<exists> giver gift. giver = gift \<and> offers giver gift father"
  by (rule the_one_offerer_can_also_be_the_offering[where christ=christ and father=father and offersTo=offers, OF assms(1)])

lemma a_sacrifice_whose_outward_gift_expresses_inward_consecration_takes_its_addressee_from_the_end_of_the_gift:
  fixes gift :: "'g"
    and recipient god :: "'p"
    and outward inward :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and creatorAndEnd :: "'p \<Rightarrow> bool"
  assumes "\<forall> g p. outward g p \<longrightarrow> inward g p"
    "\<forall> g p. inward g p \<longrightarrow> creatorAndEnd p"
    "\<forall> p. creatorAndEnd p \<longrightarrow> p = god"
    "outward gift recipient"
  shows "recipient = god \<and> inward gift recipient"
proof -
  have addressee: "\<forall> g p. outward g p \<longrightarrow> p = god" by (rule the_addressee_of_the_outward_sacrifice_follows_the_inward_offering[where outwardTo=outward and inwardTo=inward and creatorAndEnd=creatorAndEnd and god=god, OF assms(1-3)])
  with assms(1,4) show ?thesis by blast
qed

end
