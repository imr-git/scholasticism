theory Aquinas_SupplementKnowledgeAndIntercession
  imports Aquinas_SupplementCommonAndSpecialPrayers
begin

lemma abrahams_lack_of_natural_knowledge_at_an_earlier_time_does_not_exclude_later_revelation_in_the_word:
  fixes patriarch :: "'e"
    and knewNaturally revealedLater :: "'e \<Rightarrow> bool"
  assumes "\<not> knewNaturally patriarch \<and> revealedLater patriarch"
  shows "\<not> ((\<forall> s. \<not> knewNaturally s \<longrightarrow> \<not> revealedLater s))"
  using assms by blast

lemma being_spared_grief_by_dying_first_does_not_entail_complete_ignorance_if_knowledge_can_later_be_without_sorrow:
  fixes event :: "'e"
    and knownAfter grievedAfter :: "'e \<Rightarrow> bool"
  assumes "knownAfter event \<and> \<not> grievedAfter event"
  shows "\<not> ((\<forall> x. \<not> grievedAfter x \<longrightarrow> \<not> knownAfter x))"
  using assms by blast

lemma the_absence_of_visible_aid_does_not_entail_ignorance_if_intercession_is_another_form_of_help:
  fixes saint :: "'e"
    and visiblyAssists intercedes knowsNeed :: "'e \<Rightarrow> bool"
  assumes "intercedes saint \<and> \<not> visiblyAssists saint"
      "(\<forall> p. intercedes p \<longrightarrow> knowsNeed p)"
  shows "knowsNeed saint \<and> \<not> visiblyAssists saint"
  using assms by blast

lemma the_need_for_an_angels_instruction_refutes_created_omniscience_without_proving_ignorance_of_any_particular_petition:
  fixes angel matter petition :: "'e"
    and knows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> knows angel matter"
      "knows angel petition"
  shows "(\<not> ((\<forall> x. knows angel x))) \<and> knows angel petition"
  using assms by blast

lemma exclusive_immediate_knowledge_of_hearts_does_not_exclude_a_disclosed_petition_becoming_known_to_another:
  fixes saint petition :: "'e"
    and immediatelyKnows knowsByRevelation :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> immediatelyKnows saint petition \<and> knowsByRevelation saint petition"
  shows "\<not> ((\<forall> s p. knowsByRevelation s p \<longrightarrow> immediatelyKnows s p))"
  using assms by blast

lemma the_relevant_affairs_of_the_living_can_be_known_under_a_gloss_qualified_by_the_perfection_of_the_blessed:
  fixes petition :: "'e"
    and relevant knownInWord :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. relevant x \<longrightarrow> knownInWord x)"
      "relevant petition"
  shows "knownInWord petition"
  using assms by blast

lemma removing_spatial_distance_as_an_obstacle_does_not_require_that_distance_was_the_only_possible_limit_to_knowledge:
  fixes petition matter :: "'e"
    and distant known :: "'e \<Rightarrow> bool"
  assumes "distant petition \<and> known petition"
      "\<not> known matter"
  shows "\<not> ((\<forall> p. distant p \<longrightarrow> \<not> known p)) \<and> \<not> ((\<forall> p. known p))"
  using assms by blast

lemma intercession_about_a_genuinely_known_need_excludes_the_blanket_denial_of_knowledge_attributed_to_vigilantius:
  fixes saint needy :: "'e"
    and intercedesFor knowsNeedOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "intercedesFor saint needy"
      "(\<forall> s p. intercedesFor s p \<longrightarrow> knowsNeedOf s p)"
  shows "(\<exists> s p. knowsNeedOf s p)"
  using assms by blast

lemma knowledge_of_a_petition_follows_from_relevance_to_the_saints_role_without_exhaustive_knowledge_of_all_consequences_in_the_word:
  fixes petition otherMatter :: "'e"
    and relevant rightlyDesired known :: "'e \<Rightarrow> bool"
  assumes "relevant petition"
      "(\<forall> obj. relevant obj \<longrightarrow> rightlyDesired obj)"
      "(\<forall> obj. rightlyDesired obj \<longrightarrow> known obj)"
      "\<not> known otherMatter"
  shows "known petition \<and> \<not> ((\<forall> x. known x))"
  using assms by blast

lemma the_earlier_absence_of_vision_of_the_word_blocks_an_inference_from_abrahams_ignorance_to_a_permanent_limit_on_the_blessed:
  fixes earlier later :: "'e"
    and seesWord :: "'e \<Rightarrow> bool"
  assumes "\<not> seesWord earlier \<and> seesWord later"
  shows "earlier \<noteq> later"
  using assms by auto

lemma knowledge_of_adversity_does_not_force_sorrow_in_a_condition_that_the_source_describes_as_full_beatitude:
  fixes saint :: "'e"
    and knowsAdversity suffersSorrow :: "'e \<Rightarrow> bool"
  assumes "knowsAdversity saint \<and> \<not> suffersSorrow saint"
  shows "\<not> ((\<forall> p. knowsAdversity p \<longrightarrow> suffersSorrow p))"
  using assms by blast

lemma charity_and_conformity_to_divine_justice_can_restrict_visible_intervention_without_precluding_intercession:
  fixes caseAtHand :: "'e"
    and charity visibleAid intercession :: "'e \<Rightarrow> bool"
  assumes "charity caseAtHand \<and> \<not> visibleAid caseAtHand \<and> intercession caseAtHand"
  shows "\<not> ((\<forall> c. charity c \<longrightarrow> visibleAid c)) \<and> intercession caseAtHand"
  using assms by blast

lemma a_petition_revealed_to_a_created_knower_can_be_known_through_disclosure_without_self_originating_access_to_hearts:
  fixes saint prayer :: "'e"
    and revealed knowsPerSe knows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "revealed saint prayer"
      "(\<forall> s p. revealed s p \<longrightarrow> knows s p)"
      "\<not> knowsPerSe saint prayer"
  shows "knows saint prayer \<and> \<not> knowsPerSe saint prayer"
  using assms by blast

lemma greater_mercy_in_the_principal_agent_does_not_exclude_secondary_agency_unless_secondary_agency_requires_a_defect_in_the_principal:
  fixes god :: "'e"
    and fullyMerciful usesSecondary :: "'e \<Rightarrow> bool"
  assumes "fullyMerciful god \<and> usesSecondary god"
  shows "\<not> ((\<forall> p. fullyMerciful p \<longrightarrow> \<not> usesSecondary p))"
  using assms by blast

lemma a_higher_rank_of_sanctity_alone_would_fix_the_choice_of_intercessor_only_if_other_relevant_conditions_could_not_vary:
  fixes greater lesser :: "'e"
    and intrinsicRank devotion :: "'e \<Rightarrow> nat"
  assumes "intrinsicRank lesser < intrinsicRank greater"
      "devotion greater < devotion lesser"
  shows "\<not> ((\<forall> x y. intrinsicRank x < intrinsicRank y \<longrightarrow> devotion x \<le> devotion y))"
  proof
    assume h: "(\<forall>x y. intrinsicRank x < intrinsicRank y \<longrightarrow> devotion x \<le> devotion y)"
    have "devotion lesser \<le> devotion greater" using h assms(1) by blast
    with assms(2) show False by arith
  qed

lemma an_unqualified_liturgical_form_of_address_can_differ_even_when_an_act_belongs_to_christ_according_to_his_human_nature:
  fixes christ :: "'e"
    and praysAsHuman addressedAsPetitioner :: "'e \<Rightarrow> bool"
  assumes "praysAsHuman christ \<and> \<not> addressedAsPetitioner christ"
  shows "\<not> ((\<forall> p. praysAsHuman p \<longrightarrow> addressedAsPetitioner p))"
  using assms by blast

lemma presenting_a_petition_need_not_give_new_information_to_an_omniscient_addressee:
  fixes petition :: "'e"
    and presented newlyKnown :: "'e \<Rightarrow> bool"
  assumes "presented petition \<and> \<not> newlyKnown petition"
  shows "\<not> ((\<forall> r. presented r \<longrightarrow> newlyKnown r))"
  using assms by blast

lemma the_claim_that_invocation_never_changes_eligibility_fails_if_the_petitioners_devotion_is_itself_relevant:
  fixes prior afterInvocation :: "'e"
    and eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> eligible prior \<and> eligible afterInvocation"
  shows "prior \<noteq> afterInvocation"
  using assms by auto

lemma the_gloss_on_job_supports_turning_to_a_saint_to_pray_on_the_petitioners_behalf:
  fixes call :: "'e"
    and turnToSaint requestsPrayer :: "'e \<Rightarrow> bool"
  assumes "turnToSaint call"
      "(\<forall> p. turnToSaint p \<longrightarrow> requestsPrayer p)"
  shows "requestsPrayer call"
  using assms by blast

lemma the_paulinian_request_to_living_intercessors_extends_to_glorified_intercessors_only_given_the_sources_a_fortiori_principle:
  fixes living glorified :: "'e"
    and mayAddress :: "'e \<Rightarrow> bool"
    and acceptableRank :: "'e \<Rightarrow> nat"
  assumes "mayAddress living"
      "acceptableRank living \<le> acceptableRank glorified"
      "(\<forall> x y. mayAddress x \<longrightarrow> acceptableRank x \<le> acceptableRank y \<longrightarrow> mayAddress y)"
  shows "mayAddress glorified"
  using assms by blast

lemma the_litany_supplies_a_witness_to_actual_ecclesial_invocation_of_the_saints:
  fixes litany :: "'e"
    and asksSaints :: "'e \<Rightarrow> bool"
  assumes "asksSaints litany"
  shows "(\<exists> rite. asksSaints rite)"
  using assms by blast

lemma the_petitioners_return_and_the_communication_of_a_gift_share_an_intermediary_in_the_sources_dionysian_order:
  fixes god saint petitioner :: "'e"
    and grantsThrough returnsThrough :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "grantsThrough god saint petitioner"
      "(\<forall> g s p. grantsThrough g s p \<longrightarrow> returnsThrough p s g)"
  shows "(\<exists> m. grantsThrough god m petitioner \<and> returnsThrough petitioner m god)"
  using assms by blast

lemma a_secondary_cause_can_receive_its_power_from_a_principal_that_is_already_sufficient:
  fixes principal secondary :: "'e"
    and sufficient :: "'e \<Rightarrow> bool"
    and givesAgency :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sufficient principal \<and> givesAgency principal secondary"
  shows "\<not> (sufficient principal \<longrightarrow> \<not> givesAgency principal secondary)"
  using assms by blast

lemma a_lesser_rank_does_not_exclude_reason_to_invoke_a_saint_when_the_petitioner_has_special_devotion_or_another_relevant_ground:
  fixes lesser :: "'e"
    and devotion specialPatronage dueHonor reasonToInvoke :: "'e \<Rightarrow> bool"
  assumes "devotion lesser \<or> specialPatronage lesser \<or> dueHonor lesser"
      "devotion lesser \<longrightarrow> reasonToInvoke lesser"
      "specialPatronage lesser \<longrightarrow> reasonToInvoke lesser"
      "dueHonor lesser \<longrightarrow> reasonToInvoke lesser"
  shows "reasonToInvoke lesser"
  using assms by blast

lemma predication_of_a_human_act_and_unqualified_invocation_can_be_distinguished_at_the_level_of_the_one_person:
  fixes christ :: "'e"
    and humanPrayer unqualifiedPrayForUs addressedForMercy :: "'e \<Rightarrow> bool"
  assumes "humanPrayer christ"
      "\<not> unqualifiedPrayForUs christ \<and> addressedForMercy christ"
  shows "humanPrayer christ \<and> \<not> unqualifiedPrayForUs christ \<and> addressedForMercy christ"
  using assms by blast

lemma requesting_a_grant_and_inquiring_about_providence_are_intelligible_acts_even_when_no_fact_is_new_to_god:
  fixes presentation :: "'e"
    and requestsGrant considersProvidence informsGod :: "'e \<Rightarrow> bool"
  assumes "requestsGrant presentation \<or> considersProvidence presentation"
      "\<not> informsGod presentation"
  shows "(requestsGrant presentation \<or> considersProvidence presentation) \<and> \<not> informsGod presentation"
  using assms by blast

lemma the_petition_itself_can_supply_the_condition_that_makes_intercession_appropriate:
  fixes petitioner :: "'e"
    and asksDevoutly fitForIntercession :: "'e \<Rightarrow> bool"
  assumes "asksDevoutly petitioner"
      "(\<forall> p. asksDevoutly p \<longrightarrow> fitForIntercession p)"
  shows "fitForIntercession petitioner"
  using assms by blast

end
