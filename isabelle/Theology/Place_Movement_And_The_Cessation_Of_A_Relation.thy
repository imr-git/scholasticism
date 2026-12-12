theory Place_Movement_And_The_Cessation_Of_A_Relation
  imports Aquinas_Names Actual_Division_And_The_Presence_Of_Bodily_Dimensions
begin

lemma a_boundary_delimited_by_the_sign_would_give_local_presence_if_it_entailed_either_exclusive_location_or_circumscription:
  fixes body :: "'b"
    and boundedBySign exclusivelyHere circumscribed localPresence :: "'b \<Rightarrow> bool"
  assumes "boundedBySign body"
    "\<forall> b. boundedBySign b \<longrightarrow> exclusivelyHere b \<or> circumscribed b"
    "\<forall> b. exclusivelyHere b \<longrightarrow> localPresence b"
    "\<forall> b. circumscribed b \<longrightarrow> localPresence b"
  shows "localPresence body"
  using assms by blast

lemma multiple_altars_and_presence_under_anothers_dimensions_exclude_both_exclusive_and_circumscribed_location:
  fixes altar secondAltar :: "'p"
    and reallyPresent exclusivelyHere underForeign circumscribed throughOwn :: "'p \<Rightarrow> bool"
  assumes "reallyPresent altar"
    "reallyPresent secondAltar"
    "secondAltar \<noteq> altar"
    "exclusivelyHere altar \<longrightarrow> (\<forall> p. reallyPresent p \<longrightarrow> p = altar)"
    "underForeign altar"
    "\<forall> p. underForeign p \<longrightarrow> \<not> throughOwn p"
    "\<forall> p. circumscribed p \<longrightarrow> throughOwn p"
  shows "reallyPresent altar \<and> \<not> exclusivelyHere altar \<and> \<not> circumscribed altar"
proof -
  have localLimit: "\<not> circumscribed altar" by (rule substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription[where body=altar and underForeignDimensions=underForeign and locallyCircumscribed=circumscribed and throughOwnDimensions=throughOwn, OF assms(5-7)])
  from localLimit assms(1-4) show ?thesis by blast
qed

lemma the_no_vacuum_argument_identifies_the_body_as_spatial_filler_only_if_the_species_cannot_fill_the_space:
  fixes site :: "'l"
    and emptyHere breadFills bodyFills :: "'l \<Rightarrow> bool"
  assumes "\<not> emptyHere site"
    "\<not> breadFills site"
    "\<forall> l. \<not> emptyHere l \<longrightarrow> breadFills l \<or> bodyFills l"
  shows "bodyFills site"
  using assms by blast

lemma the_dimensions_of_the_species_can_fill_the_place_without_making_the_body_its_spatial_filler:
  fixes site :: "'l"
    and speciesFill emptyHere bodyFills :: "'l \<Rightarrow> bool"
  assumes "speciesFill site"
    "\<forall> l. speciesFill l \<longrightarrow> \<not> emptyHere l"
    "\<not> bodyFills site"
  shows "(\<not> emptyHere site \<and> \<not> bodyFills site) \<and> \<not> (\<forall> l. \<not> emptyHere l \<longrightarrow> bodyFills l)"
  using assms by blast

lemma counting_where_as_an_accident_would_imply_local_presence_only_if_every_accident_were_transferred_to_the_sign:
  fixes whereGiven :: "'f"
    and accidental transferred :: "'f \<Rightarrow> bool"
  assumes "accidental whereGiven"
    "\<forall> f. accidental f \<longrightarrow> transferred f"
  shows "transferred whereGiven"
  using assms by blast

lemma a_relation_to_an_extrinsic_container_is_outside_the_rule_for_intrinsic_bodily_accidents:
  fixes whereGiven :: "'f"
    and accident intrinsic directlyCovered :: "'f \<Rightarrow> bool"
  assumes "accident whereGiven"
    "\<not> intrinsic whereGiven"
    "\<forall> f. directlyCovered f \<longrightarrow> intrinsic f"
  shows "(accident whereGiven \<and> \<not> directlyCovered whereGiven) \<and> \<not> (\<forall> f. accident f \<longrightarrow> directlyCovered f)"
  using assms by blast

lemma a_body_larger_than_the_sign_cannot_be_spatially_commensurate_with_that_sign_on_the_physical_definition_of_place:
  fixes bodyMeasure placeMeasure :: "'q"
    and locallyContained :: "bool"
  assumes "bodyMeasure \<noteq> placeMeasure"
    "locallyContained \<longrightarrow> bodyMeasure = placeMeasure"
  shows "\<not> locallyContained"
  using assms by blast

lemma movement_of_what_contains_something_implies_motion_of_the_contained_only_under_a_rule_of_participation_in_that_motion:
  fixes rite :: "'r"
    and carrierMoved giftMoved :: "'r \<Rightarrow> bool"
  assumes "carrierMoved rite"
    "\<forall> r. carrierMoved r \<longrightarrow> giftMoved r"
  shows "giftMoved rite"
  using assms by blast

lemma incidental_motion_with_a_carrier_can_be_attributed_without_self_local_motion:
  fixes carrying :: "'r"
    and movedSigns attributedMotion movedLocally :: "'r \<Rightarrow> bool"
  assumes "movedSigns carrying"
    "\<forall> r. movedSigns r \<longrightarrow> attributedMotion r"
    "\<not> movedLocally carrying"
  shows "attributedMotion carrying \<and> \<not> (\<forall> r. attributedMotion r \<longrightarrow> movedLocally r)"
  using assms by blast

lemma the_passover_rule_for_the_morning_would_limit_reservation_only_if_every_temporal_feature_of_a_figure_transferred:
  fixes morning :: "'d"
    and lambRemains sacramentRemains :: "'d \<Rightarrow> bool"
  assumes "\<not> lambRemains morning"
    "\<forall> d. sacramentRemains d \<longrightarrow> lambRemains d"
  shows "\<not> sacramentRemains morning"
  using assms by blast

lemma reservation_until_the_next_day_distinguishes_the_duration_of_the_gift_from_the_time_limit_of_its_figure:
  fixes morning :: "'d"
    and speciesRemain blessingEffective lambKept :: "'d \<Rightarrow> bool"
  assumes "speciesRemain morning"
    "\<forall> d. speciesRemain d \<longrightarrow> blessingEffective d"
    "\<not> lambKept morning"
  shows "blessingEffective morning \<and> \<not> (\<forall> d. blessingEffective d \<longrightarrow> lambKept d)"
  using assms by blast

lemma independence_of_the_body_does_not_alone_make_every_relation_to_a_perishable_sign_everlasting:
  fixes later :: "'t"
    and bodyExists underSign :: "'t \<Rightarrow> bool"
  assumes "\<not> underSign later"
    "\<forall> t. bodyExists t \<longrightarrow> underSign t"
  shows "\<not> bodyExists later"
  using assms by blast

lemma a_title_can_cease_with_its_correlative_while_the_subject_undergoing_no_intrinsic_change_abides:
  fixes prior later :: "'t"
    and remaining titleApplies :: "'t \<Rightarrow> bool"
    and intrinsic :: "'t \<Rightarrow> 't"
  assumes "\<not> remaining later"
    "remaining prior"
    "\<forall> t. titleApplies t \<longleftrightarrow> remaining t"
    "intrinsic prior = intrinsic later"
  shows "titleApplies prior \<and> \<not> titleApplies later \<and> intrinsic prior = intrinsic later"
proof -
  have stable: "intrinsic later = intrinsic prior" using assms(4) by simp
  have descending: "\<not> titleApplies later \<and> titleApplies prior \<and> intrinsic later = intrinsic prior"
    by (rule temporal_predication_from_a_changed_correlative[where earlier=later and later=prior and creatureRelated=remaining and titleApplies=titleApplies and divineState=intrinsic, OF assms(1-3) stable])
  from descending show ?thesis by auto
qed

lemma rest_in_heaven_excludes_motion_in_the_same_respect_under_the_principle_of_noncontradiction:
  fixes christ :: "'b"
    and atRest intrinsicallyMoving :: "'b \<Rightarrow> bool"
  assumes "atRest christ"
    "\<forall> b. atRest b \<longrightarrow> \<not> intrinsicallyMoving b"
  shows "\<not> intrinsicallyMoving christ"
  using assms by blast

end
