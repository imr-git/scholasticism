theory The_Two_Orders_Of_Resurrection_And_Their_Cause
  imports Lombard_Resurrection_Memory_And_Suffrages_Arguments Enacted_Figures_And_The_Signs_Of_Rising
begin

lemma a_sufficient_cause_would_require_immediate_universal_resurrection_if_its_time_were_fixed_by_the_causes_presence:
  fixes easter :: "'t"
    and causePresent allRaised :: "'t \<Rightarrow> bool"
  assumes "causePresent easter"
    "\<forall> t. causePresent t \<longrightarrow> allRaised t"
  shows "allRaised easter"
  using assms by blast

lemma a_divinely_appointed_future_time_for_the_effect_need_not_be_the_time_of_the_instruments_own_rising:
  fixes easter later :: "'t"
    and effectAt :: "'t \<Rightarrow> bool"
  assumes "effectAt later"
    "\<forall> t. effectAt t \<longrightarrow> t = later"
    "easter \<noteq> later"
  shows "effectAt later \<and> \<not> effectAt easter"
  using assms by metis

lemma the_possibility_of_justice_in_another_order_would_exclude_instrumental_causation_only_if_causation_required_absolute_necessity:
  fixes other :: "'w"
    and justOutcome usesThisInstrument :: "'w \<Rightarrow> bool"
  assumes "justOutcome other"
    "\<not> usesThisInstrument other"
  shows "\<not> (\<forall> w. justOutcome w \<longrightarrow> usesThisInstrument w)"
  using assms by blast

lemma the_possibility_of_another_order_of_deliverance_does_not_cancel_the_instrument_chosen_in_this_order:
  fixes alternative actual :: "'w"
    and possible other keepsDecree usesInstrument :: "'w \<Rightarrow> bool"
  assumes "possible alternative"
    "other alternative"
    "\<forall> w. other w \<longrightarrow> \<not> usesInstrument w"
    "\<forall> w. keepsDecree w \<longrightarrow> usesInstrument w"
    "keepsDecree actual"
  shows "(possible alternative \<and> \<not> keepsDecree alternative) \<and> usesInstrument actual"
proof -
  have alternate: "possible alternative \<and> \<not> keepsDecree alternative" by (rule alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree[where alternative=alternative and possibleToGod=possible and savedByAnotherWay=other and keepsSameDecree=keepsDecree and passion=usesInstrument, OF assms(1-4)])
  from alternate assms(4,5) show ?thesis by blast
qed

lemma limiting_all_efficient_contact_to_local_touch_or_faith_would_exclude_a_distant_unbelieving_recipient:
  fixes distant :: "'p"
    and touched believes affected :: "'p \<Rightarrow> bool"
  assumes "\<not> touched distant"
    "\<not> believes distant"
    "\<forall> p. affected p \<longrightarrow> touched p \<or> believes p"
  shows "\<not> affected distant"
  using assms by blast

lemma priority_in_dignity_supplies_the_ground_of_exemplarity_while_efficiency_reaches_people_who_do_not_share_the_glorious_exemplar:
  fixes christ unjust :: "'p"
    and firstfruits inTime inRank raised conformed :: "'p \<Rightarrow> bool"
  assumes "firstfruits christ"
    "\<forall> p. firstfruits p \<longrightarrow> inTime p"
    "\<forall> p. firstfruits p \<longrightarrow> inRank p"
    "raised unjust"
    "\<not> conformed unjust"
  shows "(inTime christ \<and> inRank christ) \<and> \<not> (\<forall> p. raised p \<longrightarrow> conformed p)"
proof -
  have precedence: "inTime christ \<and> inRank christ" by (rule the_firstfruits_gloss_assigns_priority_in_dignity_as_well_as_time[where christ=christ and firstfruits=firstfruits and firstInTime=inTime and firstInRank=inRank, OF assms(1-3)])
  from precedence assms(4,5) show ?thesis by blast
qed

lemma assigning_the_restoration_of_life_to_christs_death_would_exclude_his_rising_only_if_the_causal_role_were_unique:
  fixes passion resurrection :: "'e"
    and restores :: "'e \<Rightarrow> bool"
  assumes "restores passion"
    "passion \<noteq> resurrection"
    "\<forall> a b. restores a \<longrightarrow> restores b \<longrightarrow> a = b"
  shows "\<not> restores resurrection"
  using assms by metis

lemma death_and_rising_can_share_efficient_effects_while_their_exemplary_correspondences_are_distinct:
  fixes passion rising lossOfDeath newLife :: "'e"
    and causes models :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes passion newLife"
    "causes rising newLife"
    "models passion lossOfDeath"
    "models rising newLife"
    "passion \<noteq> rising"
  shows "(\<exists> a b. a \<noteq> b \<and> causes a newLife \<and> causes b newLife) \<and> models passion lossOfDeath \<and> models rising newLife"
  using assms by blast

lemma the_gloss_on_first_corinthians_assigns_efficiency_to_christs_resurrection_for_ours:
  fixes christ ours :: "'e"
    and efficient causal :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "efficient christ ours"
    "\<forall> a b. efficient a b \<longrightarrow> causal a b"
  shows "causal christ ours"
  using assms by blast

lemma distinguishing_human_dispensation_from_divine_substance_would_preclude_a_human_instrument_only_on_an_exclusive_causal_reading:
  fixes rising :: "'e"
    and human divineByNature quickensSoul :: "'e \<Rightarrow> bool"
  assumes "human rising"
    "\<forall> e. human e \<longrightarrow> \<not> divineByNature e"
    "\<forall> e. quickensSoul e \<longrightarrow> divineByNature e"
  shows "\<not> quickensSoul rising"
  using assms by blast

lemma the_good_in_which_a_soul_participates_and_the_instrument_through_which_it_is_quickened_have_different_roles:
  fixes god createdSoul :: "'e"
    and makesBlessedByParticipation actsInstrumentally :: "'e \<Rightarrow> bool"
  assumes "makesBlessedByParticipation god"
    "\<not> makesBlessedByParticipation createdSoul"
    "actsInstrumentally createdSoul"
  shows "god \<noteq> createdSoul \<and> \<not> (\<forall> e. actsInstrumentally e \<longrightarrow> makesBlessedByParticipation e)"
  using assms by metis

lemma the_inability_of_a_body_as_such_to_quicken_a_spirit_would_exclude_only_action_by_its_own_bodily_power:
  fixes rising :: "'e"
    and byBody quickensSoul :: "'e \<Rightarrow> bool"
  assumes "\<not> byBody rising"
    "\<forall> e. quickensSoul e \<longrightarrow> byBody e"
  shows "\<not> quickensSoul rising"
  using assms by blast

lemma the_souls_renewal_can_be_attributed_to_the_risen_humanity_through_the_power_of_the_divinity_to_which_it_is_united:
  fixes risenHumanity divinity renewal :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and native :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "instrumentOf risenHumanity divinity"
    "produces divinity renewal"
    "\<forall> x y z. instrumentOf x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
    "\<not> native risenHumanity renewal"
  shows "(produces risenHumanity renewal \<and> produces divinity renewal) \<and> \<not> native risenHumanity renewal"
proof -
  have efficacy: "produces risenHumanity renewal \<and> produces divinity renewal" by (rule instrumental_human_action_does_not_displace_the_principal_divine_cause[where humanAct=risenHumanity and divinePower=divinity and miracle=renewal and instrumentOf=instrumentOf and produces=produces, OF assms(1-3)])
  from efficacy assms(4) show ?thesis by blast
qed

lemma universal_bodily_rising_and_the_exclusion_of_some_from_spiritual_renewal_do_not_give_the_two_effects_identical_scope:
  fixes excluded :: "'p"
    and living earlierDead dies rises renewed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. living p \<or> earlierDead p"
    "\<forall> p. living p \<longrightarrow> dies p"
    "\<forall> p. earlierDead p \<longrightarrow> dies p"
    "\<forall> p. dies p \<longrightarrow> rises p"
    "\<not> renewed excluded"
  shows "(\<forall> p. rises p) \<and> \<not> (\<forall> p. rises p \<longrightarrow> renewed p)"
proof -
  have universal: "\<forall> p. dies p \<and> rises p" by (rule those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture[where living=living and earlierDead=earlierDead and dies=dies and rises=rises, OF assms(1-4)])
  from universal assms(5) show ?thesis by blast
qed

lemma the_universal_reach_of_judgment_does_not_require_universal_justification:
  fixes excluded :: "'p"
    and judged justified risesBodily :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. judged p"
    "\<forall> p. judged p \<longrightarrow> risesBodily p"
    "\<not> justified excluded"
  shows "(\<forall> p. risesBodily p) \<and> (\<exists> p. judged p \<and> \<not> justified p)"
  using assms by blast

lemma the_apocalypses_attribution_of_the_washing_away_of_sin_to_christs_blood_does_not_by_itself_exclude_another_cause:
  fixes passion rising :: "'e"
    and remits :: "'e \<Rightarrow> bool"
  assumes "remits passion"
    "passion \<noteq> rising"
    "\<forall> x y. remits x \<longrightarrow> remits y \<longrightarrow> x = y"
  shows "\<not> remits rising"
  using assms by metis

lemma remission_and_newness_of_life_have_distinct_exemplars_within_one_justification:
  fixes passion rising remission newLife :: "'e"
    and causes models :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<forall> e. e = passion \<or> e = rising \<longrightarrow> causes e remission \<and> causes e newLife"
    "models passion remission"
    "models rising newLife"
  shows "(causes passion newLife \<and> causes rising remission) \<and> models passion remission \<and> models rising newLife"
  using assms by blast

lemma the_psalm_gloss_and_romans_assign_effects_to_soul_and_body_at_different_times:
  fixes now future :: "'t"
    and soulEffect bodyEffect :: "'t \<Rightarrow> bool"
  assumes "soulEffect now \<and> bodyEffect future"
    "future \<noteq> now"
  shows "\<exists> t u. t \<noteq> u \<and> soulEffect t \<and> bodyEffect u"
  using assms by metis

end
