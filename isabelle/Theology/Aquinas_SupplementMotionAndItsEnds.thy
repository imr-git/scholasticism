theory Aquinas_SupplementMotionAndItsEnds
  imports Aquinas_SupplementExtentAndTouch
begin

lemma being_carried_would_exclude_agility_only_if_every_instance_of_carriage_indicated_dependence:
  fixes saint :: "'person"
    and carried dependent agile :: "'person \<Rightarrow> bool"
  assumes "carried saint"
    "\<forall> x. carried x \<longrightarrow> dependent x"
    "\<forall> x. agile x \<longrightarrow> \<not> dependent x"
  shows "\<not> agile saint"
  using assms by auto

lemma motion_in_multiple_directions_would_require_labour_if_every_departure_from_one_natural_direction_were_laborious:
  fixes move :: "'kind"
    and naturalDirection laborious agile :: "'kind \<Rightarrow> bool"
  assumes "\<not> naturalDirection move"
    "\<forall> m. \<not> naturalDirection m \<longrightarrow> laborious m"
    "\<forall> m. agile m \<longrightarrow> \<not> laborious m"
  shows "\<not> agile move"
  using assms by auto

lemma the_priority_of_sensation_would_exclude_a_gift_of_motion_only_under_the_objections_separate_gift_rule:
  fixes namedSensoryGift namedMotorGift :: "bool"
  assumes "\<not> namedSensoryGift"
    "namedMotorGift \<longrightarrow> namedSensoryGift"
  shows "\<not> namedMotorGift"
  using assms by auto

lemma unchanged_shape_and_size_entail_unchanged_speed_only_if_morphology_completely_determines_the_moving_disposition:
  fixes earlier later :: "'kind"
    and shape size speed :: "'kind \<Rightarrow> nat"
    and design :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "shape earlier = shape later"
    "size earlier = size later"
    "\<forall> x. speed x = design (shape x) (size x)"
  shows "speed earlier = speed later"
  using assms by simp

lemma reading_raised_in_power_as_lively_mobility_supports_agility_under_the_glosss_interpretation:
  fixes saint :: "'person"
    and raisedInPower livelyMobile ready :: "'person \<Rightarrow> bool"
  assumes "raisedInPower saint"
    "\<forall> x. raisedInPower x \<longrightarrow> livelyMobile x"
    "\<forall> x. livelyMobile x \<longrightarrow> ready x"
  shows "livelyMobile saint \<and> ready saint"
  using assms by auto

lemma excluding_sluggishness_gives_agility_if_the_two_exhaust_the_relevant_modes_of_obedience:
  fixes saint :: "'person"
    and spiritual sluggish agile :: "'person \<Rightarrow> bool"
  assumes "spiritual saint"
    "\<forall> x. spiritual x \<longrightarrow> \<not> sluggish x"
    "agile saint \<or> sluggish saint"
  shows "agile saint"
  using assms by auto

lemma the_souls_formal_role_and_its_capacity_to_move_the_body_explain_two_distinct_gifts:
  fixes body :: "'kind"
    and instrument formed corporeal ready :: "'kind \<Rightarrow> bool"
  assumes "instrument body"
    "\<forall> k. instrument k \<longrightarrow> formed k"
    "\<forall> k. formed k \<longrightarrow> corporeal k"
    "\<forall> k. formed k \<longrightarrow> instrument k \<longrightarrow> ready k"
  shows "corporeal body \<and> ready body"
  using spiritual_subjection_as_to_being_precedes_the_souls_use_of_the_body_as_mover[where body=body and actsAsInstrument=instrument and formedBySoul=formed and corporeal=corporeal] assms by blast

lemma the_fifth_element_proposal_for_agility_inherits_the_constituent_objection_already_applied_to_subtlety:
  fixes celestial dominance naturalSource :: "bool"
  assumes "\<not> celestial"
    "naturalSource \<longrightarrow> dominance"
    "dominance \<longrightarrow> celestial"
  shows "\<not> naturalSource"
  using the_earlier_exclusion_of_a_celestial_constituent_also_blocks_a_celestial_source_of_subtlety[where celestial=celestial and dominant=dominance and sourceOfGift=naturalSource] assms by blast

lemma ceremonial_carriage_is_compatible_with_the_travellers_own_power_to_move:
  fixes saint :: "'person"
    and carried selfMoving needsBearer :: "'person \<Rightarrow> bool"
  assumes "carried saint \<and> selfMoving saint"
    "\<forall> x. selfMoving x \<longrightarrow> \<not> needsBearer x"
  shows "\<not> (\<forall> x. carried x \<longrightarrow> needsBearer x)"
  using assms by auto

lemma sufficient_power_and_a_fully_disposed_instrument_leave_no_unmet_demand_in_the_effort_model:
  fixes demand power readiness :: "nat"
  assumes "demand \<le> power + readiness"
  shows "demand - (power + readiness) = 0"
  using assms by arith

lemma readiness_for_all_operations_encompasses_sensation_as_well_as_local_movement:
  fixes perception movement :: "'kind"
    and commanded served :: "'kind \<Rightarrow> bool"
  assumes "commanded perception \<and> commanded movement"
    "\<forall> k. commanded k \<longrightarrow> served k"
  shows "served perception \<and> served movement"
  using assms by auto

lemma the_same_shape_and_size_can_accompany_a_new_disposition_for_action:
  fixes old new :: "'kind"
    and shape size readiness :: "'kind \<Rightarrow> nat"
  assumes "shape old = shape new \<and> size old = size new"
    "readiness old \<noteq> readiness new"
  shows "\<not> (\<forall> a b. shape a = shape b \<longrightarrow> size a = size b \<longrightarrow> readiness a = readiness b)"
  using assms by auto

lemma no_motion_follows_only_if_every_incompleteness_of_location_counts_as_a_defect_of_glory:
  fixes body :: "'kind"
    and moves incomplete defect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. moves k \<longrightarrow> incomplete k"
    "\<forall> k. incomplete k \<longrightarrow> defect k"
    "\<not> defect body"
  shows "\<not> moves body"
  using assms by auto

lemma absence_of_absolute_need_excludes_motion_only_if_every_intended_end_responds_to_such_a_need:
  fixes event :: "'kind"
    and movement pursuesEnd absoluteNeed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. movement e \<longrightarrow> pursuesEnd e"
    "\<forall> e. pursuesEnd e \<longrightarrow> absoluteNeed e"
    "\<not> absoluteNeed event"
  shows "\<not> movement event"
  using assms by auto

lemma a_ranking_of_participation_through_motion_does_not_by_itself_rank_every_other_use_of_motion:
  fixes action :: "'kind"
    and moves forParticipation :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. moves e \<longrightarrow> forParticipation e"
    "\<not> forParticipation action"
  shows "\<not> moves action"
  using assms by auto

lemma stability_of_the_soul_excludes_bodily_motion_only_under_an_unqualified_transfer_of_stability:
  fixes fixedInGod stableInternally movesLocally :: "bool"
  assumes "fixedInGod"
    "fixedInGod \<longrightarrow> stableInternally"
    "stableInternally \<longrightarrow> \<not> movesLocally"
  shows "\<not> movesLocally"
  using assms by auto

lemma a_fixed_entitlement_to_a_place_would_fix_actual_occupancy_only_if_the_two_always_coincided:
  fixes person :: "'kind"
    and assigned occupied :: "'kind \<Rightarrow> nat"
    and before after :: "nat"
  assumes "assigned person = before"
    "occupied person = assigned person"
    "after \<noteq> before"
  shows "occupied person \<noteq> after"
  using assms by simp

lemma the_images_of_running_and_flying_supply_motion_without_fatigue:
  fixes saint :: "'person"
    and runs moves fatigued :: "'person \<Rightarrow> bool"
  assumes "runs saint \<and> \<not> fatigued saint"
    "\<forall> x. runs x \<longrightarrow> moves x"
  shows "\<exists> x. moves x \<and> \<not> fatigued x"
  using assms by auto

lemma the_ascent_from_earth_to_heaven_requires_at_least_one_change_of_site:
  fixes before after earth heaven :: "nat"
    and site :: "nat \<Rightarrow> nat"
  assumes "site before = earth"
    "site after = heaven"
    "earth \<noteq> heaven"
  shows "\<not> (\<forall> t. site t = site before)"
  using assms by metis

lemma a_change_of_site_preserves_beatitude_when_its_object_is_present_at_both_sites:
  fixes a b :: "nat"
    and godPresent beatified :: "nat \<Rightarrow> bool"
  assumes "a \<noteq> b"
    "\<forall> p. godPresent p"
    "\<forall> p. godPresent p \<longrightarrow> beatified p"
  shows "beatified a \<and> beatified b \<and> a \<noteq> b"
  using assms by auto

lemma motion_can_change_site_while_preserving_the_same_subject_and_its_intrinsic_measure:
  fixes person firstSite laterSite :: "nat"
  assumes "firstSite \<noteq> laterSite"
  shows "subjectAtSite person firstSite \<noteq> subjectAtSite person laterSite \<and> siteOfOccurrence (subjectAtSite person firstSite) \<noteq> siteOfOccurrence (subjectAtSite person laterSite)"
  using assms by (simp add: subjectAtSite_def siteOfOccurrence_def)

lemma a_motion_can_be_needed_to_display_a_power_without_being_needed_to_preserve_beatitude:
  fixes moves displays blessedAtRest :: "bool"
  assumes "\<not> moves \<and> blessedAtRest"
    "displays \<longrightarrow> moves"
  shows "blessedAtRest \<and> \<not> displays"
  using assms by auto

lemma motion_to_demonstrate_a_power_need_not_acquire_the_good_already_possessed:
  fixes humanDisplay heavenlyGeneration heavenlyDisplay acquisition :: "bool"
  assumes "\<not> acquisition"
    "humanDisplay"
    "heavenlyDisplay \<longrightarrow> heavenlyGeneration"
    "\<not> heavenlyGeneration"
  shows "(humanDisplay \<and> \<not> acquisition) \<and> \<not> heavenlyDisplay"
  using assms by auto

lemma fixed_interior_perfection_can_be_carried_between_distinct_sites:
  fixes person firstSite laterSite :: "nat"
    and perfection :: "nat \<Rightarrow> bool"
  assumes "firstSite \<noteq> laterSite"
    "perfection person"
  shows "perfection person \<and> subjectAtSite person firstSite \<noteq> subjectAtSite person laterSite"
  using motion_can_change_site_while_preserving_the_same_subject_and_its_intrinsic_measure[of firstSite laterSite person] assms by (simp add: subjectAtSite_def)

lemma retaining_title_to_a_place_can_ground_joy_even_during_absence:
  fixes appointed actualSite :: "nat"
    and due joy :: "nat \<Rightarrow> bool"
  assumes "due appointed"
    "actualSite \<noteq> appointed"
    "\<forall> p. due p \<longrightarrow> joy p"
  shows "joy appointed \<and> actualSite \<noteq> appointed"
  using assms by auto

end
