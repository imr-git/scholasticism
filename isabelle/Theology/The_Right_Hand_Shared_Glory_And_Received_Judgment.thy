theory The_Right_Hand_Shared_Glory_And_Received_Judgment
  imports Worship_And_Mediation Lombard_Appropriation_Arguments Celestial_Precedence_And_The_Entrance_Of_The_Head
begin

lemma the_incorporeality_of_god_excludes_a_right_side_if_the_term_is_given_its_spatial_sense:
  fixes father :: "'p"
    and bodily localRight :: "'p \<Rightarrow> bool"
  assumes "\<not> bodily father"
    "\<forall> p. localRight p \<longrightarrow> bodily p"
  shows "\<not> localRight father"
  using assms by blast

lemma damascenes_restriction_of_local_right_to_circumscribed_subjects_leaves_the_predication_of_glory_available:
  fixes father :: "'p"
    and circumscribed hasLocalRight glorious :: "'p \<Rightarrow> bool"
  assumes "\<not> circumscribed father"
    "\<forall> p. hasLocalRight p \<longrightarrow> circumscribed p"
    "glorious father"
  shows "glorious father \<and> \<not> hasLocalRight father"
  using assms by blast

lemma the_geometric_reciprocity_of_right_and_left_would_place_the_father_to_the_left_on_a_spatial_reading:
  fixes father son :: "'p"
    and right left :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "right son father"
    "\<forall> a b. right a b \<longrightarrow> left b a"
  shows "left father son"
  using assms by blast

lemma taking_right_as_beatitude_and_left_as_misery_prevents_the_positional_reciprocity_from_carrying_over:
  fixes father son :: "'p"
    and blessed miserable :: "'p \<Rightarrow> bool"
  assumes "blessed son"
    "\<not> miserable father"
  shows "\<not> (blessed son \<longrightarrow> miserable father)"
  using assms by blast

lemma the_vision_of_christ_standing_would_exclude_sitting_if_both_were_opposed_postures_at_one_time:
  fixes christ :: "'p"
    and standing seated :: "'p \<Rightarrow> bool"
  assumes "standing christ"
    "\<forall> p. standing p \<longrightarrow> \<not> seated p"
  shows "\<not> seated christ"
  using assms by blast

lemma the_standing_helper_of_stephen_can_also_be_the_seated_judge:
  fixes christ :: "'p"
    and helps judges :: "'p \<Rightarrow> bool"
  assumes "helps christ"
    "judges christ"
  shows "(\<exists> p. helps p \<and> judges p) \<and> \<not> (\<forall> p. helps p \<longrightarrow> \<not> judges p)"
  using assms by blast

lemma mark_ascribes_ascent_and_session_to_the_same_lord_jesus:
  fixes lord :: "'p"
    and ascended sits :: "'p \<Rightarrow> bool"
  assumes "ascended lord \<and> sits lord"
  shows "\<exists> p. ascended p \<and> sits p"
  using assms by blast

lemma the_title_right_hand_would_exclude_sitting_at_the_right_if_the_two_predicates_were_exclusive:
  fixes son :: "'p"
    and namedRight sitsRight :: "'p \<Rightarrow> bool"
  assumes "namedRight son"
    "\<forall> p. namedRight p \<longrightarrow> \<not> sitsRight p"
  shows "\<not> sitsRight son"
  using assms by blast

lemma a_name_appropriated_to_the_son_can_be_used_alongside_a_perfection_common_to_the_three:
  fixes son spirit :: "'p"
    and glorious namedRight :: "'p \<Rightarrow> bool"
  assumes "glorious spirit"
    "namedRight son"
    "\<not> namedRight spirit"
  shows "namedRight son \<and> \<not> (\<forall> p. glorious p \<longrightarrow> namedRight p)"
  using assms by blast

lemma two_clauses_in_mark_would_exclude_divine_session_if_they_required_the_same_natural_respect:
  fixes divine :: "'r"
    and takenUp seated :: "'r \<Rightarrow> bool"
  assumes "\<not> takenUp divine"
    "\<forall> r. seated r \<longrightarrow> takenUp r"
  shows "\<not> seated divine"
  using assms by blast

lemma eternal_possession_by_origin_and_the_human_reception_of_honor_are_distinct_grounds_for_attributing_it:
  fixes divine human :: "'r"
    and honor assumedInto :: "'r \<Rightarrow> bool"
  assumes "honor divine"
    "\<not> assumedInto divine"
    "assumedInto human"
  shows "assumedInto human \<and> \<not> (\<forall> r. honor r \<longrightarrow> assumedInto r)"
  using assms by blast

lemma a_symmetric_rule_based_solely_on_equality_would_reverse_the_persons_named_in_the_creed:
  fixes father son :: "'p"
    and equal sitsWith :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "equal son father"
    "\<forall> a b. equal a b \<longrightarrow> equal b a"
    "\<forall> a b. equal a b \<longrightarrow> sitsWith a b"
  shows "sitsWith father son"
  using assms by blast

lemma the_common_divine_perfections_do_not_reverse_the_order_of_origin_named_in_the_creed:
  fixes father son spirit :: "'p"
    and nature :: "'p \<Rightarrow> 'n"
    and absolute :: "'m \<Rightarrow> 'n \<Rightarrow> bool"
    and title :: "'p \<Rightarrow> 'm"
    and origin :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mark :: "'m"
  assumes "\<forall> p. p = father \<or> p = son \<or> p = spirit"
    "nature father = nature son \<and> nature son = nature spirit"
    "title father \<noteq> title son \<and> title son \<noteq> title spirit \<and> title father \<noteq> title spirit"
    "origin son father"
    "\<not> origin father son"
  shows "(absolute mark (nature son) \<longleftrightarrow> absolute mark (nature father)) \<and> origin son father \<and> \<not> origin father son"
proof -
  have shared: "\<forall> p q k. absolute k (nature p) \<longleftrightarrow> absolute k (nature q)" by (rule conjunct1[OF shared_essential_perfections_and_exclusive_personal_titles_can_hold_for_all_three_persons[where father=father and son=son and spirit=spirit and nature=nature and absolute=absolute and properName=title, OF assms(1-3)]])
  from shared assms(4,5) show ?thesis by blast
qed

lemma damascene_attributes_the_divine_glory_to_the_son_before_the_incarnation:
  fixes before :: "'t"
    and sonHasGlory incarnate :: "'t \<Rightarrow> bool"
  assumes "sonHasGlory before"
    "\<not> incarnate before"
  shows "\<not> (\<forall> t. sonHasGlory t \<longrightarrow> incarnate t)"
  using assms by blast

lemma denying_essential_divine_glory_of_human_nature_excludes_session_only_under_an_essential_glory_reading:
  fixes human :: "'r"
    and essentiallyDivine seated :: "'r \<Rightarrow> bool"
  assumes "\<not> essentiallyDivine human"
    "\<forall> r. seated r \<longrightarrow> essentiallyDivine r"
  shows "\<not> seated human"
  using assms by blast

lemma one_person_receives_the_honor_of_the_word_in_his_flesh_even_with_distinct_grounds_of_honor:
  fixes christ :: "'p"
    and created uncreated :: "'g"
    and recipient :: "'g \<Rightarrow> 'p"
  assumes "recipient created = christ"
    "recipient uncreated = christ"
    "created \<noteq> uncreated"
  shows "(\<forall> p. p = recipient created \<or> p = recipient uncreated \<longleftrightarrow> p = christ) \<and> created \<noteq> uncreated"
  by (rule many_reasons_for_honour_can_terminate_in_exactly_one_person[where christ=christ and created=created and uncreated=uncreated and recipient=recipient, OF assms(1-3)])

lemma the_human_subjection_predicated_by_paul_would_exclude_coregency_if_every_coregent_were_unqualifiedly_equal:
  fixes human :: "'r"
    and subject coregent :: "'r \<Rightarrow> bool"
  assumes "subject human"
    "\<forall> r. coregent r \<longrightarrow> \<not> subject r"
  shows "\<not> coregent human"
  using assms by blast

lemma subjection_in_human_nature_and_judicial_precedence_over_creatures_can_belong_to_the_same_subject:
  fixes human :: "'r"
    and subject rulesCreatures :: "'r \<Rightarrow> bool"
  assumes "subject human"
    "rulesCreatures human"
  shows "\<not> (\<forall> r. subject r \<longrightarrow> \<not> rulesCreatures r)"
  using assms by blast

lemma a_gloss_equating_session_with_the_father_would_exclude_human_session_under_this_one_interpretation:
  fixes human :: "'r"
    and equalToFather sessionAsEquality :: "'r \<Rightarrow> bool"
  assumes "\<not> equalToFather human"
    "\<forall> r. sessionAsEquality r \<longrightarrow> equalToFather r"
  shows "\<not> sessionAsEquality human"
  using assms by blast

lemma superiority_to_creatures_does_not_require_equality_of_the_assumed_nature_with_the_father:
  fixes human :: "'r"
    and exceedsCreatures equalsFather :: "'r \<Rightarrow> bool"
  assumes "exceedsCreatures human"
    "\<not> equalsFather human"
  shows "\<not> (\<forall> r. exceedsCreatures r \<longrightarrow> equalsFather r)"
  using assms by blast

lemma the_assumed_man_who_underwent_judgment_is_identified_with_the_one_who_will_judge:
  fixes christ :: "'p"
    and wasJudged willJudge :: "'p \<Rightarrow> bool"
  assumes "wasJudged christ \<and> willJudge christ"
  shows "\<exists> p. wasJudged p \<and> willJudge p"
  using assms by blast

lemma ephesians_would_distribute_the_prerogative_to_all_members_if_being_seated_in_christ_meant_holding_his_individual_office:
  fixes disciple :: "'p"
    and inHead personalSeat :: "'p \<Rightarrow> bool"
  assumes "inHead disciple"
    "\<forall> p. inHead p \<longrightarrow> personalSeat p"
  shows "personalSeat disciple"
  using assms by blast

lemma an_event_already_accomplished_in_the_head_can_still_be_future_in_his_members:
  fixes head member :: "'p"
    and risenInSelf countsInHead :: "'p \<Rightarrow> bool"
  assumes "risenInSelf head"
    "countsInHead member"
    "\<not> risenInSelf member"
  shows "risenInSelf head \<and> \<not> (\<forall> p. countsInHead p \<longrightarrow> risenInSelf p)"
  using assms by blast

lemma if_session_meant_only_being_blessed_it_would_extend_to_other_blessed_persons:
  fixes saint :: "'p"
    and blessed sits :: "'p \<Rightarrow> bool"
  assumes "blessed saint"
    "\<forall> p. blessed p \<longrightarrow> sits p"
  shows "sits saint"
  using assms by blast

lemma sharing_beatitude_does_not_entail_having_it_with_christs_proper_dominion:
  fixes christ saint :: "'p"
    and properSeat blessed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. properSeat p \<longrightarrow> p = christ"
    "saint \<noteq> christ"
    "blessed saint"
  shows "blessed saint \<and> \<not> properSeat saint"
proof -
  have distinctive: "\<not> properSeat saint" by (rule a_unique_personal_prerogative_cannot_be_distributed_to_every_blessed_creature[where christ=christ and other=saint and sitsAtRightHand=properSeat, OF assms(1,2)])
  from assms(3) distinctive show ?thesis by blast
qed

lemma sharing_christs_throne_would_mean_sharing_the_fathers_throne_if_the_two_relations_were_transitive:
  fixes victor christ father :: "'p"
    and sitsWith :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sitsWith victor christ"
    "sitsWith christ father"
    "\<forall> a b c. sitsWith a b \<longrightarrow> sitsWith b c \<longrightarrow> sitsWith a c"
  shows "sitsWith victor father"
  using assms by blast

lemma the_saints_receiving_judgment_from_christ_and_christ_receiving_it_from_the_father_differ_in_immediate_source:
  fixes father christ saint :: "'p"
    and fromWhom :: "'p \<Rightarrow> 'p"
  assumes "fromWhom christ = father"
    "fromWhom saint = christ"
    "christ \<noteq> father"
  shows "fromWhom (fromWhom saint) = father \<and> fromWhom saint \<noteq> father"
  using assms by metis

lemma a_prepared_place_at_christs_side_would_extend_the_unique_prerogative_if_the_requested_and_creedal_seats_were_identified:
  fixes appointed :: "'p"
    and byChrist properSeat :: "'p \<Rightarrow> bool"
  assumes "byChrist appointed"
    "\<forall> p. byChrist p \<longrightarrow> properSeat p"
  shows "\<exists> p. properSeat p"
  using assms by blast

lemma a_request_for_precedence_among_christs_followers_does_not_require_a_claim_to_the_fathers_unique_right_hand:
  fixes son :: "'p"
    and sharesJudgment properSeat :: "'p \<Rightarrow> bool"
  assumes "sharesJudgment son"
    "\<not> properSeat son"
  shows "\<not> (\<forall> p. sharesJudgment p \<longrightarrow> properSeat p)"
  using assms by blast

lemma hebrews_denies_the_angels_the_invitation_it_reserves_for_the_son:
  fixes angel :: "'p"
    and angelic invited :: "'p \<Rightarrow> bool"
  assumes "angelic angel"
    "\<forall> p. angelic p \<longrightarrow> \<not> invited p"
  shows "\<exists> p. angelic p \<and> \<not> invited p"
  using assms by blast

end
