theory The_Increase_Of_Grace_And_Freedom_Of_Profession
  imports Aquinas_Missions The_Meaning_Of_The_Form_And_The_Order_Of_The_Two_Characters
begin

lemma the_sending_of_the_spirit_to_the_baptized_recipient_carries_the_condition_of_grace_established_in_the_prima:
  fixes spirit :: "'d"
    and recipient :: "'p"
    and sent :: "'d \<Rightarrow> 'p \<Rightarrow> bool"
    and enjoys graced :: "'p \<Rightarrow> bool"
  assumes "sent spirit recipient"
    "\<forall> p. sent spirit p \<longrightarrow> enjoys p"
    "\<forall> p. enjoys p \<longrightarrow> graced p"
  shows "enjoys recipient \<and> graced recipient"
proof -
  have rule: "\<forall> p. sent spirit p \<longrightarrow> graced p" by (rule the_invisible_mission_requires_sanctifying_grace[where p=spirit and sent=sent and freeEnjoyment=enjoys and graced=graced, OF assms(2-3)])
  show ?thesis using rule assms(1-2) by blast
qed

lemma washing_away_guilt_would_exclude_a_further_gift_of_grace_only_if_such_grace_responds_exclusively_to_unremitted_guilt:
  fixes recipient :: "'p"
    and guilty givenGrace :: "'p \<Rightarrow> bool"
  assumes "\<not> guilty recipient"
    "\<forall> p. givenGrace p \<longrightarrow> guilty p"
  shows "\<not> givenGrace recipient"
  using assms by blast

lemma growth_in_justice_supplies_an_office_of_grace_beyond_the_initial_remission_of_guilt:
  fixes justPerson :: "'p"
    and guilty strengthened aidedByGrace :: "'p \<Rightarrow> bool"
  assumes "\<not> guilty justPerson"
    "strengthened justPerson"
    "\<forall> p. strengthened p \<longrightarrow> aidedByGrace p"
  shows "aidedByGrace justPerson \<and> \<not> (\<forall> p. aidedByGrace p \<longrightarrow> guilty p)"
  using assms by blast

lemma the_argument_from_the_greatest_need_assumes_that_need_for_an_effect_is_sufficient_for_ordinary_reception:
  fixes adult :: "'p"
    and needsGrace admitted :: "'p \<Rightarrow> bool"
  assumes "needsGrace adult"
    "\<not> admitted adult"
  shows "\<not> (\<forall> p. needsGrace p \<longrightarrow> admitted p)"
  using assms by blast

lemma a_precept_of_prior_repentance_for_conscious_fault_does_not_decide_every_case_of_undetected_fault:
  fixes adult :: "'p"
    and fault conscious mustConfess graceRemits :: "'p \<Rightarrow> bool"
  assumes "fault adult \<and> \<not> conscious adult"
    "\<forall> p. conscious p \<longrightarrow> mustConfess p"
    "\<forall> p. fault p \<longrightarrow> \<not> conscious p \<longrightarrow> graceRemits p"
  shows "(fault adult \<and> graceRemits adult) \<and> (\<forall> p. conscious p \<longrightarrow> mustConfess p) \<and> \<not> (\<forall> p. graceRemits p \<longrightarrow> conscious p)"
  using assms by blast

lemma an_additional_form_of_one_species_would_conflict_with_the_assumed_uniqueness_in_the_same_recipient:
  fixes prior later :: "'f"
    and inSubject commonSpecies :: "'f \<Rightarrow> bool"
  assumes "inSubject prior \<and> inSubject later"
    "commonSpecies prior \<and> commonSpecies later"
    "\<forall> x y. inSubject x \<longrightarrow> inSubject y \<longrightarrow> commonSpecies x \<longrightarrow> commonSpecies y \<longrightarrow> x = y"
  shows "prior = later"
  using assms by blast

lemma increase_in_the_common_grace_can_preserve_its_identity_while_a_distinct_sacramental_effect_is_added:
  fixes baptism confirmation :: "'t"
    and commonGrace :: "'t \<Rightarrow> 'g"
    and publicStrength :: "'t \<Rightarrow> bool"
  assumes "commonGrace baptism = commonGrace confirmation"
    "publicStrength confirmation"
    "\<not> publicStrength baptism"
  shows "commonGrace baptism = commonGrace confirmation \<and> \<not> (\<forall> x y. commonGrace x = commonGrace y \<longrightarrow> (publicStrength x \<longleftrightarrow> publicStrength y))"
  using assms by blast

lemma the_same_spirits_gifts_at_the_font_and_in_confirmation_have_distinct_termini_in_the_letter:
  fixes font confirmation :: "'a"
    and giver :: "'a \<Rightarrow> 'g"
    and effect :: "'a \<Rightarrow> 'e"
    and innocence growth :: "'e"
  assumes "giver font = giver confirmation"
    "effect font = innocence"
    "effect confirmation = growth"
    "innocence \<noteq> growth"
  shows "giver font = giver confirmation \<and> effect font \<noteq> effect confirmation"
  using assms by metis

lemma the_excellence_objection_restricts_recipients_only_if_excellence_is_reserved_to_a_proper_subset:
  fixes ordinary :: "'p"
    and excelling eligible :: "'p \<Rightarrow> bool"
  assumes "\<not> excelling ordinary"
    "\<forall> p. eligible p \<longrightarrow> excelling p"
  shows "\<not> (\<forall> p. eligible p)"
  using assms by blast

lemma growth_relative_to_ones_own_childhood_can_be_open_to_all_without_making_each_person_superior_to_another:
  fixes earlier later :: "'t"
    and improvement :: "'p \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool"
    and precedesAll :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "\<forall> p. improvement p later earlier"
    "\<not> precedesAll member"
  shows "(\<forall> p. improvement p later earlier) \<and> \<not> (\<forall> p. improvement p later earlier \<longrightarrow> precedesAll p)"
  using assms by blast

lemma physical_childhood_would_prevent_spiritual_maturity_if_it_were_measured_by_the_same_age:
  fixes infant :: "'p"
    and bodilyYoung matureInSpirit :: "'p \<Rightarrow> bool"
  assumes "bodilyYoung infant"
    "\<forall> p. bodilyYoung p \<longrightarrow> \<not> matureInSpirit p"
  shows "\<not> matureInSpirit infant"
  using assms by blast

lemma wisdoms_age_measured_by_character_allows_the_child_witness_to_refute_a_chronological_threshold:
  fixes child :: "'p"
    and adult steadfast matureInSpirit :: "'p \<Rightarrow> bool"
  assumes "\<not> adult child"
    "steadfast child"
    "\<forall> p. steadfast p \<longrightarrow> matureInSpirit p"
  shows "matureInSpirit child \<and> \<not> (\<forall> p. matureInSpirit p \<longrightarrow> adult p)"
  using assms by blast

lemma the_objection_about_women_depends_on_transferring_an_entrance_rule_for_worldly_contests_to_spiritual_witness:
  fixes woman :: "'p"
    and admittedInWorld eligibleForWitness :: "'p \<Rightarrow> bool"
  assumes "\<not> admittedInWorld woman"
    "\<forall> p. eligibleForWitness p \<longrightarrow> admittedInWorld p"
  shows "\<not> eligibleForWitness woman"
  using assms by blast

lemma a_womans_constancy_as_a_witness_refutes_eligibility_measured_by_admission_to_a_worldly_contest:
  fixes witness :: "'p"
    and excludedInWorld steadfast eligible :: "'p \<Rightarrow> bool"
  assumes "excludedInWorld witness \<and> steadfast witness"
    "\<forall> p. steadfast p \<longrightarrow> eligible p"
  shows "(eligible witness \<and> excludedInWorld witness) \<and> \<not> (\<forall> p. excludedInWorld p \<longrightarrow> \<not> eligible p)"
  using assms by blast

lemma the_dying_persons_lack_of_future_earthly_trial_undermines_the_rite_only_if_its_entire_value_lies_in_meeting_that_trial:
  fixes dying :: "'p"
    and futureTrial benefits :: "'p \<Rightarrow> bool"
  assumes "\<not> futureTrial dying"
    "\<forall> p. benefits p \<longrightarrow> futureTrial p"
  shows "\<not> benefits dying"
  using assms by blast

lemma fuller_perfection_at_resurrection_supplies_a_reason_to_confirm_a_dying_person_without_a_future_earthly_trial:
  fixes dying :: "'p"
    and earthlyTrial lastingPerfection benefits :: "'p \<Rightarrow> bool"
  assumes "\<not> earthlyTrial dying"
    "lastingPerfection dying"
    "\<forall> p. lastingPerfection p \<longrightarrow> benefits p"
  shows "benefits dying \<and> \<not> (\<forall> p. benefits p \<longrightarrow> earthlyTrial p)"
  using assms by blast

lemma reading_the_house_at_pentecost_as_the_church_extends_the_signified_plenitude_to_its_members:
  fixes member represented offered :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. member p \<longrightarrow> represented p"
    "\<forall> p. represented p \<longrightarrow> offered p"
  shows "\<forall> p. member p \<longrightarrow> offered p"
  using assms by blast

lemma the_scope_of_baptismal_washing_controls_the_location_of_confirmation_only_if_both_signs_share_the_same_physical_extent:
  fixes baptism confirmation :: "'r"
    and whole confined :: "'r \<Rightarrow> bool"
  assumes "whole baptism"
    "whole baptism \<longrightarrow> whole confirmation"
    "\<forall> r. whole r \<longrightarrow> \<not> confined r"
  shows "\<not> confined confirmation"
  using assms by blast

lemma a_sign_of_public_witness_can_be_localized_although_the_regeneration_perfected_concerns_the_whole_person:
  fixes person :: "'p"
    and forehead :: "'s"
    and renewed :: "'p \<Rightarrow> bool"
    and marked visible :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "renewed person"
    "marked person forehead"
    "\<forall> p s. marked p s \<longrightarrow> visible p s"
  shows "renewed person \<and> (\<exists> s. marked person s \<and> visible person s)"
  using assms by blast

lemma taking_the_seat_of_strength_as_its_required_site_would_prefer_the_heart_to_the_forehead:
  fixes heart forehead :: "'s"
    and fitting :: "'s \<Rightarrow> bool"
  assumes "forehead \<noteq> heart"
    "\<forall> s. fitting s \<longrightarrow> s = heart"
  shows "\<not> fitting forehead"
  using assms by blast

lemma the_origin_of_courage_and_the_place_visible_to_others_can_be_distinct_sites:
  fixes heart forehead :: "'s"
    and sourceOfCourage showsToOthers :: "'s \<Rightarrow> bool"
  assumes "sourceOfCourage heart"
    "showsToOthers forehead"
    "\<not> showsToOthers heart"
  shows "(sourceOfCourage heart \<and> showsToOthers forehead) \<and> heart \<noteq> forehead"
  using assms by metis

lemma taking_the_organ_of_utterance_as_the_necessary_place_of_the_sign_would_select_the_mouth:
  fixes mouth forehead :: "'s"
    and marked :: "'s \<Rightarrow> bool"
  assumes "forehead \<noteq> mouth"
    "\<forall> s. marked s \<longrightarrow> s = mouth"
  shows "\<not> marked forehead"
  using assms by blast

lemma a_person_may_already_confess_while_still_needing_freedom_from_the_obstacles_to_public_profession:
  fixes hesitant :: "'p"
    and speaks hindered freelyConfesses :: "'p \<Rightarrow> bool"
  assumes "speaks hesitant"
    "hindered hesitant"
    "\<forall> p. freelyConfesses p \<longrightarrow> \<not> hindered p"
  shows "speaks hesitant \<and> \<not> (\<forall> p. speaks p \<longrightarrow> freelyConfesses p)"
  using assms by blast

lemma rabanus_identifies_two_sites_and_assigns_the_two_anointings_to_distinct_offices:
  fixes priestly episcopal :: "'r"
    and crown forehead :: "'s"
    and site :: "'r \<Rightarrow> 's"
  assumes "site priestly = crown"
    "site episcopal = forehead"
    "crown \<noteq> forehead"
  shows "site priestly \<noteq> site episcopal \<and> priestly \<noteq> episcopal"
  using assms by metis

end
