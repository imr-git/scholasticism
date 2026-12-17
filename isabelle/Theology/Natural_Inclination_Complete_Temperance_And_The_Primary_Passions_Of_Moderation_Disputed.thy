theory Natural_Inclination_Complete_Temperance_And_The_Primary_Passions_Of_Moderation_Disputed
  imports Moral_Passion_Order What_A_Common_Precept_Can_Determine_And_What_Counsel_Commends_Disputed
begin

lemma the_appeal_to_natural_attraction_excludes_temperance_only_if_every_attraction_is_already_proportionate_to_a_rational_agent:
  fixes attractive fitting restrainedByTemperance :: "'g \<Rightarrow> bool"
    and pleasure :: "'g"
  assumes "\<forall> g. attractive g \<longrightarrow> fitting g"
    "attractive pleasure"
    "\<forall> g. fitting g \<longrightarrow> \<not> restrainedByTemperance g"
  shows "\<not> restrainedByTemperance pleasure"
  using assms by blast

lemma an_outwardly_moderate_person_lacking_another_virtue_challenges_connection_only_if_outward_moderation_is_perfect_habit:
  fixes appearsModerate perfectlyTemperate possessesOtherVirtue :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "appearsModerate person"
    "\<not> possessesOtherVirtue person"
    "\<forall> p. perfectlyTemperate p \<longrightarrow> possessesOtherVirtue p"
  shows "\<exists> p. appearsModerate p \<and> \<not> perfectlyTemperate p"
  using assms by blast

lemma enumerating_the_gifts_already_assigned_to_other_virtues_excludes_a_correspondence_only_if_assignments_are_exclusive:
  fixes givenToOther correspondsToTemperance :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. givenToOther g"
    "\<forall> g. givenToOther g \<longrightarrow> \<not> correspondsToTemperance g"
  shows "\<not> (\<exists> g. correspondsToTemperance g)"
  using assms by blast

lemma augustines_classification_of_temperance_is_supported_by_its_direction_to_the_good_of_reason:
  fixes rationallyModerated accordsWithReason humanGood :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "rationallyModerated act"
    "\<forall> a. rationallyModerated a \<longrightarrow> accordsWithReason a"
    "\<forall> a. accordsWithReason a \<longrightarrow> humanGood a"
  shows "humanGood act"
  by (rule temperance_serves_the_human_good_through_rational_moderation[where response=act and rationallyModerated=rationallyModerated and accordsWithReason=accordsWithReason and humanGood=humanGood]) (use assms in auto)+

lemma restraining_an_immoderate_pleasure_is_consistent_with_pursuing_the_pleasure_that_fits_human_rational_nature:
  fixes rationallyFit permitted restrained :: "'g \<Rightarrow> bool"
    and fittingPleasure excess :: "'g"
  assumes "rationallyFit fittingPleasure"
    "\<not> rationallyFit excess"
    "\<forall> g. rationallyFit g \<longrightarrow> permitted g"
    "\<forall> g. (\<not> rationallyFit g) \<longrightarrow> restrained g"
  shows "permitted fittingPleasure \<and> restrained excess"
  using assms by blast

lemma deeds_of_natural_or_habituated_moderation_can_fall_short_of_perfect_temperance_where_another_perfect_virtue_is_absent:
  fixes performsModerateDeeds prudent :: "'p \<Rightarrow> bool"
    and hasPerfect rightEnd :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and person :: "'p"
    and temperance missingVirtue :: "'v"
  assumes "performsModerateDeeds person"
    "\<not> hasPerfect person missingVirtue"
    "\<forall> x v. hasPerfect x v \<longrightarrow> prudent x"
    "\<forall> x. prudent x \<longrightarrow> (\<forall> v. rightEnd x v)"
    "\<forall> x v. prudent x \<longrightarrow> rightEnd x v \<longrightarrow> hasPerfect x v"
  shows "performsModerateDeeds person \<and> \<not> hasPerfect person temperance"
proof (intro conjI notI)
  show "performsModerateDeeds person" by (rule assms(1))
next
  assume h: "hasPerfect person temperance"
  have all: "\<forall>v. hasPerfect person v" by (rule perfect_moral_virtues_are_connected_through_prudence[where agent=person and v=temperance and hasPerfect=hasPerfect and rightEnd=rightEnd and prudent=prudent, OF h assms(3-5)])
  from all[THEN spec, of missingVirtue] assms(2) show False by contradiction
qed

lemma filial_fear_can_correspond_to_hope_in_its_primary_reference_and_to_temperance_in_restraining_an_attractive_occasional_offense:
  fixes trustsAid fearsWithdrawal fearsDefectOfAid restrainsExcess :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsAid person"
    "fearsWithdrawal person"
    "\<forall> p. trustsAid p \<longrightarrow> \<not> fearsDefectOfAid p"
    "\<forall> p. fearsWithdrawal p \<longrightarrow> restrainsExcess p"
  shows "(\<exists> p. trustsAid p \<and> fearsWithdrawal p \<and> \<not> fearsDefectOfAid p) \<and> restrainsExcess person"
proof
  show "\<exists>p. trustsAid p \<and> fearsWithdrawal p \<and> \<not> fearsDefectOfAid p"
    by (rule trust_in_divine_help_is_compatible_with_fearing_ones_own_withdrawal_from_it[where person=person and trustsAid=trustsAid and fearsWithdrawal=fearsWithdrawal and fearsDefectOfAid=fearsDefectOfAid, OF assms(1-3)])
  show "restrainsExcess person" using assms(2,4) by blast
qed

lemma augustines_integrity_before_god_can_be_common_to_virtues_without_identifying_their_particular_objects:
  fixes preservesIntegrity :: "'v \<Rightarrow> bool"
    and object :: "'v \<Rightarrow> 'v"
    and temperance justice :: "'v"
  assumes "preservesIntegrity temperance \<and> preservesIntegrity justice"
    "\<forall> a b. preservesIntegrity a \<longrightarrow> preservesIntegrity b \<longrightarrow> object a = object b"
  shows "object temperance = object justice"
  using assms by blast

lemma ambroses_tranquility_of_mind_establishes_shared_benefit_without_identifying_its_most_difficult_source_of_disturbance:
  fixes quietsMind :: "'v \<Rightarrow> bool"
    and matter :: "'v \<Rightarrow> 'm"
    and temperance other :: "'v"
  assumes "quietsMind temperance \<and> quietsMind other"
    "matter temperance \<noteq> matter other"
  shows "\<not> (\<forall> v w. quietsMind v \<longrightarrow> quietsMind w \<longrightarrow> matter v = matter w)"
  using assms by blast

lemma ciceros_attribution_of_becomingness_to_just_deeds_does_not_give_every_becoming_deed_the_strict_matter_of_temperance:
  fixes measured strictTemperance concernsStrongestAttractions :: "'a \<Rightarrow> bool"
    and justAct :: "'a"
  assumes "measured justAct"
    "\<not> concernsStrongestAttractions justAct"
    "\<forall> a. strictTemperance a \<longrightarrow> concernsStrongestAttractions a"
  shows "\<exists> a. measured a \<and> \<not> strictTemperance a"
  by (rule moderation_in_general_outreaches_temperance_in_its_strict_matter[where judgmentAct=justAct and measured=measured and strictTemperance=strictTemperance and concernsStrongestAttractions=concernsStrongestAttractions]) (use assms in auto)+

lemma aristotles_special_temperance_can_occupy_a_proper_subclass_of_the_field_of_moderation:
  fixes calledCity :: "'x \<Rightarrow> bool"
    and Rome another :: "'x"
  assumes "calledCity Rome"
    "calledCity another"
    "another \<noteq> Rome"
  shows "calledCity Rome \<and> \<not> (\<forall> x. calledCity x \<longrightarrow> x = Rome)"
  using assms by blast

lemma the_integrity_protected_by_all_virtues_can_be_threatened_in_a_special_way_by_a_strong_attraction:
  fixes restrainsAttraction avertsDeviation preservesIntegrity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "restrainsAttraction act"
    "\<forall> a. restrainsAttraction a \<longrightarrow> avertsDeviation a"
    "\<forall> a. avertsDeviation a \<longrightarrow> preservesIntegrity a"
  shows "preservesIntegrity act"
  using assms by blast

lemma a_source_of_particular_unrest_can_give_temperance_an_eminent_role_in_the_tranquility_common_to_many_virtues:
  fixes governsStrongDisturbance helpsTranquility :: "'a \<Rightarrow> bool"
    and temperateAct otherAct :: "'a"
  assumes "governsStrongDisturbance temperateAct"
    "\<forall> a. governsStrongDisturbance a \<longrightarrow> helpsTranquility a"
    "helpsTranquility otherAct"
    "\<not> governsStrongDisturbance otherAct"
  shows "helpsTranquility temperateAct \<and> \<not> (\<forall> a. helpsTranquility a \<longrightarrow> governsStrongDisturbance a)"
  using assms by blast

lemma proportion_and_the_removal_of_a_source_of_disorder_supply_two_grounds_for_associating_beauty_with_temperance:
  fixes proportionate avertsDeformity beautifulByOrder beautifulByRemoval :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "proportionate act"
    "avertsDeformity act"
    "\<forall> a. proportionate a \<longrightarrow> beautifulByOrder a"
    "\<forall> a. avertsDeformity a \<longrightarrow> beautifulByRemoval a"
  shows "beautifulByOrder act \<and> beautifulByRemoval act"
  using assms by blast

lemma ciceros_general_language_about_passions_excludes_a_primary_object_only_if_every_related_passion_is_primary:
  fixes related primary :: "'p \<Rightarrow> bool"
    and sorrow :: "'p"
  assumes "related sorrow"
    "\<not> primary sorrow"
  shows "\<not> (\<forall> p. related p \<longrightarrow> primary p)"
  using assms by blast

lemma a_more_difficult_fear_need_not_be_the_passion_that_requires_temperances_characteristic_restraint:
  fixes harder :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and primarilyRestrained :: "'p \<Rightarrow> bool"
    and fear desire :: "'p"
  assumes "harder fear desire"
    "primarilyRestrained desire"
    "\<forall> p q. harder p q \<longrightarrow> primarilyRestrained q \<longrightarrow> primarilyRestrained p"
  shows "primarilyRestrained fear"
  using assms by blast

lemma the_moderation_of_external_work_does_not_imply_that_it_is_the_immediate_passion_moderated_by_temperance:
  fixes externallyMeasured directlyRegulated :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "externallyMeasured work"
    "\<forall> a. externallyMeasured a \<longrightarrow> directlyRegulated a"
  shows "directlyRegulated work"
  using assms by blast

lemma isidores_restraint_of_desire_is_principal_even_when_related_sorrow_is_an_indirect_concern:
  fixes absenceOfPleasure relatedSorrow concernsIndirectly :: "'a \<Rightarrow> bool"
    and deprivation :: "'a"
  assumes "absenceOfPleasure deprivation"
    "\<forall> a. absenceOfPleasure a \<longrightarrow> relatedSorrow a"
    "\<forall> a. relatedSorrow a \<longrightarrow> concernsIndirectly a"
  shows "concernsIndirectly deprivation"
  by (rule sorrow_at_absent_pleasure_can_enter_temperance_as_a_secondary_object[where deprivation=deprivation and absenceOfDesiredPleasure=absenceOfPleasure and givesRelatedSorrow=relatedSorrow and indirectlyConcernsTemperance=concernsIndirectly]) (use assms in auto)+

lemma the_prior_desire_for_a_good_is_distinguished_from_the_later_hope_conditioned_by_it: "Moral_Passion_Order.stage Desire < Moral_Passion_Order.stage Hope"
  by (rule hope_between_desire_and_joy[THEN conjunct1])

lemma restraining_an_attraction_and_steadfastly_resisting_an_unreasonable_retreat_are_distinct_offices:
  fixes excessiveAttraction aversionFromDueGood callsForRestraint callsForFirmness :: "'p \<Rightarrow> bool"
    and desire fear :: "'p"
  assumes "excessiveAttraction desire"
    "aversionFromDueGood fear"
    "\<forall> p. excessiveAttraction p \<longrightarrow> callsForRestraint p"
    "\<forall> p. aversionFromDueGood p \<longrightarrow> callsForFirmness p"
  shows "callsForRestraint desire \<and> callsForFirmness fear"
  using assms by blast

lemma a_measured_external_act_can_follow_from_the_measure_applied_to_its_interior_source:
  fixes moderated :: "'p \<Rightarrow> bool"
    and proceedsFrom :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and measuredEffect :: "'a \<Rightarrow> bool"
    and passion :: "'p"
    and act :: "'a"
  assumes "moderated passion"
    "proceedsFrom act passion"
    "\<forall> a p. proceedsFrom a p \<longrightarrow> moderated p \<longrightarrow> measuredEffect a"
  shows "measuredEffect act"
  using assms by blast

end
