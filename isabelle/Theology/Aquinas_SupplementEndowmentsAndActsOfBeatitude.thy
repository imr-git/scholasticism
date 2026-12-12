theory Aquinas_SupplementEndowmentsAndActsOfBeatitude
  imports Aquinas_SupplementCompassionAndTheObjectOfJoy
begin

lemma a_rule_directing_the_use_of_a_dowry_to_the_groom_excludes_the_bride_only_if_all_receipt_is_receipt_for_use:
  fixes bride groom :: "'kind"
    and receives :: "'kind \<Rightarrow> bool"
  assumes "bride \<noteq> groom"
    "\<forall> k. receives k \<longrightarrow> k = groom"
  shows "\<not> receives bride"
  using assms by auto

lemma identifying_the_donor_solely_as_the_grooms_father_would_exclude_the_gift_if_the_two_father_roles_were_disjoint:
  fixes donor :: "'kind"
    and bridesFather groomsFather givesDowry :: "'kind \<Rightarrow> bool"
  assumes "groomsFather donor"
    "\<forall> k. groomsFather k \<longrightarrow> \<not> bridesFather k"
    "\<forall> k. givesDowry k \<longrightarrow> bridesFather k"
  shows "\<not> givesDowry donor"
  using assms by auto

lemma absence_of_burdens_excludes_an_endowment_only_if_burden_relief_is_its_essential_function:
  fixes gift burden :: "bool"
  assumes "\<not> burden"
    "gift \<longrightarrow> burden"
  shows "\<not> gift"
  using assms by auto

lemma parity_between_betrothal_and_homecoming_would_transfer_the_absence_of_endowments_to_the_later_stage:
  fixes betrothal homecoming :: "nat"
    and endowed :: "nat \<Rightarrow> bool"
  assumes "\<not> endowed betrothal"
    "endowed homecoming \<longrightarrow> endowed betrothal"
  shows "\<not> endowed homecoming"
  using assms by auto

lemma an_exclusively_external_definition_would_exclude_the_internal_honors_of_the_blessed:
  fixes gift :: "'kind"
    and external dowry :: "'kind \<Rightarrow> bool"
  assumes "\<not> external gift"
    "\<forall> k. dowry k \<longrightarrow> external k"
  shows "\<not> dowry gift"
  using assms by auto

lemma the_ecclesial_marriage_image_supports_an_endowment_at_the_entry_into_the_bridegrooms_house:
  fixes saints :: "'kind"
    and entersBridally endowed :: "'kind \<Rightarrow> bool"
  assumes "entersBridally saints"
    "\<forall> k. entersBridally k \<longrightarrow> endowed k"
  shows "endowed saints"
  using assms by auto

lemma using_greater_delight_to_argue_for_a_dowry_requires_the_relevant_gift_to_follow_that_comparison:
  fixes earthly spiritual :: "'kind"
    and delight :: "'kind \<Rightarrow> nat"
    and endowed :: "'kind \<Rightarrow> bool"
  assumes "endowed earthly"
    "delight earthly < delight spiritual"
    "\<forall> x y. delight x < delight y \<longrightarrow> endowed x \<longrightarrow> endowed y"
  shows "endowed spiritual"
  using assms(1,2) assms(3)[rule_format, where x=earthly and y=spiritual] by blast

lemma isaiahs_bridal_ornament_falls_under_the_figurative_dowry_on_the_reading_adopted:
  fixes garment :: "'kind"
    and bridalAdornment endowment :: "'kind \<Rightarrow> bool"
  assumes "bridalAdornment garment"
    "\<forall> k. bridalAdornment k \<longrightarrow> endowment k"
  shows "\<exists> k. bridalAdornment k \<and> endowment k"
  using assms by auto

lemma a_permanent_adornment_of_bride_and_household_supplies_a_ground_for_the_transferred_name:
  fixes glory :: "'kind"
    and adorns retained supports analogous :: "'kind \<Rightarrow> bool"
  assumes "adorns glory \<and> retained glory \<and> supports glory"
    "\<forall> k. adorns k \<longrightarrow> retained k \<longrightarrow> supports k \<longrightarrow> analogous k"
  shows "analogous glory"
  using assms by auto

lemma a_person_substituting_for_the_brides_side_can_supply_a_dowry_without_reversing_its_legal_direction:
  fixes groom :: "'kind"
    and brideSide donorNormallyOnGroomSide :: "'kind \<Rightarrow> bool"
  assumes "brideSide groom \<and> donorNormallyOnGroomSide groom"
  shows "\<not> (\<forall> k. donorNormallyOnGroomSide k \<longrightarrow> \<not> brideSide k)"
  using assms by auto

lemma the_groom_can_have_use_of_an_item_while_the_bride_retains_ownership:
  fixes bride groom :: "'person"
    and user owner :: "'person \<Rightarrow> bool"
  assumes "user groom"
    "owner bride"
    "\<forall> x y. owner x \<longrightarrow> owner y \<longrightarrow> x = y"
    "groom \<noteq> bride"
  shows "owner bride \<and> \<not> owner groom"
  using assms(2,4) assms(3)[rule_format, where x=groom and y=bride] by blast

lemma the_common_divine_principle_of_external_action_allows_distinct_personal_appropriations_of_one_gift:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and powerFrom :: "'kind \<Rightarrow> 'kind"
    and externalPower :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son \<and> nature son = nature spirit"
    "\<forall> p. externalPower p = powerFrom (nature p)"
  shows "externalPower father = externalPower son \<and> externalPower son = externalPower spirit"
  using one_creative_principle_common_to_the_persons[where father=father and son=son and spirit=spirit and nature=nature and powerFrom=powerFrom and creativePower=externalPower, OF assms] .

lemma providing_solace_does_not_require_a_burden_to_have_preceded_it:
  fixes glory :: "'kind"
    and bringsJoy removesBurden :: "'kind \<Rightarrow> bool"
  assumes "bringsJoy glory \<and> \<not> removesBurden glory"
  shows "\<not> (\<forall> k. bringsJoy k \<longrightarrow> removesBurden k)"
  using assms by auto

lemma the_timing_of_the_endowment_tracks_homecoming_and_can_differ_from_the_time_of_betrothal:
  fixes betrothal arrival :: "nat"
    and presentWith endowed :: "nat \<Rightarrow> bool"
  assumes "\<not> presentWith betrothal \<and> presentWith arrival"
    "\<forall> n. endowed n \<longleftrightarrow> presentWith n"
  shows "\<not> endowed betrothal \<and> endowed arrival"
  using assms by auto

lemma a_shared_function_of_adornment_need_not_preserve_whether_the_ornament_is_interior:
  fixes glory :: "'kind"
    and adorns external :: "'kind \<Rightarrow> bool"
  assumes "adorns glory \<and> \<not> external glory"
  shows "\<not> (\<forall> k. adorns k \<longrightarrow> external k)"
  using assms by auto

lemma calling_both_happiness_and_endowment_ornaments_requires_a_converse_before_identifying_them:
  fixes beatitude :: "'kind"
    and ornament dowry :: "'kind \<Rightarrow> bool"
  assumes "ornament beatitude"
    "\<forall> k. ornament k \<longrightarrow> dowry k"
  shows "dowry beatitude"
  using assms by auto

lemma what_joins_bride_and_groom_counts_as_an_endowment_only_if_the_connection_covers_the_act_itself:
  fixes act :: "'kind"
    and joins endowment :: "'kind \<Rightarrow> bool"
  assumes "joins act"
    "\<forall> k. joins k \<longrightarrow> endowment k"
  shows "endowment act"
  using assms by auto

lemma calling_vision_an_endowment_identifies_beatitude_with_it_only_if_vision_has_the_same_referent:
  fixes vision beatitude :: "'kind"
    and endowment :: "'kind \<Rightarrow> bool"
  assumes "vision = beatitude"
    "endowment vision"
  shows "endowment beatitude"
  using assms by auto

lemma a_cause_of_enjoyment_is_identical_to_happiness_only_under_a_stronger_identity_rule:
  fixes fruition beatitude :: "'kind"
    and makesHappy endowed :: "'kind \<Rightarrow> bool"
  assumes "makesHappy fruition \<and> endowed fruition"
    "\<forall> k. makesHappy k \<longrightarrow> k = beatitude"
  shows "endowed beatitude"
  using assms by auto

lemma perfecting_a_state_makes_an_endowment_a_part_only_under_a_part_whole_reading_of_the_collection:
  fixes gift :: "'kind"
    and contributes part :: "'kind \<Rightarrow> bool"
  assumes "contributes gift"
    "\<forall> k. contributes k \<longrightarrow> part k"
  shows "part gift"
  using assms by auto

lemma a_gratuitous_title_and_a_title_of_recompense_distinguish_the_objects_only_if_the_two_titles_are_exclusive_here:
  fixes gift beatitude :: "'kind"
    and gratuitous :: "'kind \<Rightarrow> bool"
  assumes "gratuitous gift"
    "\<not> gratuitous beatitude"
  shows "gift \<noteq> beatitude"
  using assms by auto

lemma two_distinct_endowments_cannot_both_be_identical_with_one_and_the_same_beatitude:
  fixes first second beatitude :: "'kind"
  assumes "first \<noteq> second"
  shows "\<not> (first = beatitude \<and> second = beatitude)"
  using assms by auto

lemma a_body_oriented_gift_falls_outside_beatitude_classed_only_by_the_highest_facultys_act:
  fixes bodilyGift :: "'kind"
    and endowment highestAct :: "'kind \<Rightarrow> bool"
  assumes "endowment bodilyGift \<and> \<not> highestAct bodilyGift"
  shows "\<not> (\<forall> k. endowment k \<longrightarrow> highestAct k)"
  using assms by auto

lemma the_disposition_and_the_perfect_exercise_are_distinct_under_the_articles_account_of_their_categories:
  fixes gift beatitude :: "'kind"
    and habit operation :: "'kind \<Rightarrow> bool"
  assumes "habit gift \<and> operation beatitude"
    "\<forall> k. habit k \<longrightarrow> \<not> operation k"
  shows "gift \<noteq> beatitude"
  using assms by auto

lemma a_beauty_produced_by_an_ornament_can_be_distinguished_from_the_ornament_which_enables_it:
  fixes ornament fruit :: "'kind"
    and operation :: "'kind \<Rightarrow> bool"
  assumes "\<not> operation ornament \<and> operation fruit"
  shows "ornament \<noteq> fruit"
  using assms by auto

lemma disposing_toward_a_union_and_being_that_union_in_act_do_not_have_the_same_order_to_the_end:
  fixes gift union :: "'kind"
    and prepares :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prepares gift union"
    "\<forall> k. \<not> prepares k k"
  shows "gift \<noteq> union"
  using assms by auto

lemma light_as_a_stable_principle_of_sight_can_remain_distinct_from_the_actual_seeing:
  fixes light sight :: "'kind"
    and endowed act :: "'kind \<Rightarrow> bool"
  assumes "endowed light \<and> \<not> act light"
    "act sight"
  shows "light \<noteq> sight \<and> endowed light"
  using assms by auto

lemma the_same_act_and_disposition_distinction_applies_to_fruition:
  fixes habitual actual :: "'kind"
    and endowed act :: "'kind \<Rightarrow> bool"
  assumes "endowed habitual \<and> \<not> act habitual"
    "act actual"
  shows "habitual \<noteq> actual"
  using light_as_a_stable_principle_of_sight_can_remain_distinct_from_the_actual_seeing[where light=habitual and sight=actual and endowed=endowed and act=act, OF assms] by blast

lemma ordination_to_a_common_end_is_a_wider_relation_than_essential_constituency:
  fixes disposition :: "'kind"
    and orderedTo partOf :: "'kind \<Rightarrow> bool"
  assumes "orderedTo disposition \<and> \<not> partOf disposition"
  shows "\<not> (\<forall> k. orderedTo k \<longrightarrow> partOf k)"
  using assms by auto

end
