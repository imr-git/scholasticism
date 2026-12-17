theory Aquinas_SupplementPlaceAndRecompense
  imports Aquinas_SupplementStatusAndMaintenance
begin

lemma the_boethian_objection_excludes_bodily_location_of_a_separated_soul_given_the_absence_of_a_body:
  fixes soul :: "'e"
    and inCorporealManner accompaniesBody :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. inCorporealManner s \<longrightarrow> accompaniesBody s)"
      "\<not> accompaniesBody soul"
  shows "\<not> inCorporealManner soul"
  using assms by blast

lemma complete_indifference_with_respect_to_the_only_allowed_criterion_rules_out_a_unique_better_fit:
  fixes site alternative :: "'e"
    and chosen :: "'e \<Rightarrow> bool"
    and betterFit :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. chosen x \<longrightarrow> x \<noteq> y \<longrightarrow> betterFit x y)"
      "site \<noteq> alternative"
      "\<not> betterFit site alternative"
  shows "\<not> chosen site"
  using assms by blast

lemma the_absence_of_both_reward_and_punishment_excludes_an_assignment_if_those_are_exhaustive:
  fixes site :: "'e"
    and assigned reward punishment :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. assigned p \<longrightarrow> reward p \<or> punishment p)"
      "\<not> reward site \<and> \<not> punishment site"
  shows "\<not> assigned site"
  using assms by blast

lemma the_empyrean_example_refutes_the_blanket_claim_that_no_incorporeal_being_can_be_assigned_a_bodily_place:
  fixes angel heaven :: "'e"
    and incorporeal bodilyPlace :: "'e \<Rightarrow> bool"
    and assignedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "incorporeal angel"
      "bodilyPlace heaven \<and> assignedTo angel heaven"
  shows "\<not> ((\<forall> s p. incorporeal s \<longrightarrow> bodilyPlace p \<longrightarrow> \<not> assignedTo s p))"
  using assms by blast

lemma two_reports_in_gregory_supply_distinct_assignment_witnesses_if_the_reports_are_accepted:
  fixes paschasius theodoric baths gehenna :: "'e"
    and assigned :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "assigned paschasius baths \<and> assigned theodoric gehenna"
      "baths \<noteq> gehenna"
  shows "(\<exists> p q. p \<noteq> q \<and> assigned paschasius p \<and> assigned theodoric q)"
  using assms by blast

lemma positive_and_impeded_participation_can_be_assigned_distinct_sites_without_making_the_souls_substantial_forms_of_those_sites:
  fixes one other heaven contraryPlace :: "'e"
    and participates impeded :: "'e \<Rightarrow> bool"
    and assigned formsBodyOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "participates one \<and> impeded other"
      "(\<forall> s. participates s \<longrightarrow> assigned s heaven)"
      "(\<forall> s. impeded s \<longrightarrow> assigned s contraryPlace)"
      "(\<forall> s p. \<not> formsBodyOf s p)"
      "heaven \<noteq> contraryPlace"
  shows "(\<exists> p q. p \<noteq> q \<and> assigned one p \<and> assigned other q \<and> \<not> formsBodyOf one p \<and> \<not> formsBodyOf other q)"
  using assms by blast

lemma the_usual_mode_of_bodily_location_is_not_exhaustive_if_the_source_admits_spiritual_assignment:
  fixes soul site :: "'e"
    and bodilyMode spiritualMode :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritualMode soul site"
      "\<not> bodilyMode soul site"
  shows "\<not> ((\<forall> s p. spiritualMode s p \<longrightarrow> bodilyMode s p))"
  using assms by blast

lemma proportional_correspondence_can_hold_across_orders_that_do_not_share_a_literal_quality:
  fixes sourceOfLife sun :: "'e"
    and proportion sameQuality :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "proportion sourceOfLife sun"
      "\<not> sameQuality sourceOfLife sun"
  shows "\<not> ((\<forall> x y. proportion x y \<longrightarrow> sameQuality x y))"
  using assms by blast

lemma awareness_of_an_assigned_place_can_affect_the_soul_without_a_direct_bodily_action_by_that_place:
  fixes soul place :: "'e"
    and knowsAssignment directBodilyAction affectsByAwareness :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "knowsAssignment soul place"
      "(\<forall> s p. knowsAssignment s p \<longrightarrow> affectsByAwareness s p)"
      "\<not> directBodilyAction place soul"
  shows "affectsByAwareness soul place \<and> \<not> directBodilyAction place soul"
  using assms by blast

lemma the_psalm_gloss_would_exclude_immediate_heaven_only_if_it_denied_present_access_to_the_same_good:
  fixes heaven doubleGlory :: "'e"
    and deniedBeforeLast :: "'e \<Rightarrow> bool"
  assumes "deniedBeforeLast doubleGlory"
      "\<not> deniedBeforeLast heaven"
  shows "heaven \<noteq> doubleGlory"
  using assms by auto

lemma a_difference_between_periods_can_be_explained_by_embodiment_with_the_same_assigned_place:
  fixes before after :: "'e"
    and site :: "'e \<Rightarrow> nat"
    and embodied :: "'e \<Rightarrow> bool"
  assumes "\<not> embodied before \<and> embodied after"
      "site before = site after"
  shows "before \<noteq> after \<and> site before = site after"
  using assms by auto

lemma increased_collective_joy_supplies_a_reason_for_deferral_only_if_it_compensates_for_the_loss_from_waiting:
  fixes gain loss :: "nat"
  assumes "gain < loss"
  shows "\<not> loss \<le> gain"
  using assms by arith

lemma requiring_a_preceding_sentence_for_each_award_does_not_identify_that_award_with_the_added_good_at_final_judgment:
  fixes soulGood bodilyGood :: "'e"
    and priorToLast addedAtLast :: "'e \<Rightarrow> bool"
  assumes "priorToLast soulGood \<and> addedAtLast bodilyGood"
      "(\<forall> g. priorToLast g \<longrightarrow> \<not> addedAtLast g)"
  shows "soulGood \<noteq> bodilyGood"
  using assms by auto

lemma the_pauline_promise_applied_at_the_dissolution_of_the_earthly_dwelling_yields_a_heavenly_dwelling:
  fixes subject :: "'e"
    and dissolved reservedDwelling received :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. dissolved x \<longrightarrow> reservedDwelling x \<longrightarrow> received x)"
      "dissolved subject \<and> reservedDwelling subject"
  shows "received subject"
  using assms by blast

lemma the_pauline_and_lukan_readings_supply_a_positive_and_a_negative_case_at_death:
  fixes paul richMan christ heaven hell :: "'e"
    and withPerson inPlace :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "withPerson paul christ"
      "inPlace christ heaven"
      "(\<forall> p. withPerson p christ \<longrightarrow> inPlace christ heaven \<longrightarrow> inPlace p heaven)"
      "inPlace richMan hell"
  shows "inPlace paul heaven \<and> inPlace richMan hell"
  using assms by blast

datatype condition_at_separation = ReadyForReward | NeedsPurification | LiableToFinalPenalty
datatype initial_recompense = ImmediateReward | PriorPurification | ImmediatePenalty
fun first_recompense :: "condition_at_separation \<Rightarrow> initial_recompense" where
 "first_recompense ReadyForReward = ImmediateReward" |
 "first_recompense NeedsPurification = PriorPurification" |
 "first_recompense LiableToFinalPenalty = ImmediatePenalty"
lemma an_outstanding_purification_explains_why_immediate_routing_can_delay_the_final_reward:
 "(first_recompense c = PriorPurification \<longleftrightarrow> c = NeedsPurification) \<and> (first_recompense c = ImmediateReward \<longleftrightarrow> c = ReadyForReward)"
 by (cases c; simp)

lemma postponement_of_the_double_robe_is_compatible_with_possession_of_the_first_robe_alone:
  fixes soul :: "'e"
    and spiritualGlory bodilyGlory :: "'e \<Rightarrow> bool"
  assumes "spiritualGlory soul \<and> \<not> bodilyGlory soul"
  shows "spiritualGlory soul \<and> \<not> (spiritualGlory soul \<and> bodilyGlory soul)"
  using assms by blast

lemma continued_occupation_of_one_place_and_cessation_of_another_are_jointly_possible_across_the_resurrection:
  fixes permanent temporary :: "'e"
    and occupiedBefore occupiedAfter :: "'e \<Rightarrow> bool"
  assumes "occupiedBefore permanent \<and> occupiedAfter permanent"
      "occupiedBefore temporary \<and> \<not> occupiedAfter temporary"
  shows "((\<exists> p. occupiedBefore p \<and> occupiedAfter p)) \<and> ((\<exists> p. occupiedBefore p \<and> \<not> occupiedAfter p))"
  using assms by blast

lemma a_common_origin_of_bodies_does_not_supply_a_common_origin_of_individually_created_souls:
  fixes bodyCase soulCase :: "'e"
    and throughCommonGeneration :: "'e \<Rightarrow> bool"
  assumes "throughCommonGeneration bodyCase \<and> \<not> throughCommonGeneration soulCase"
  shows "bodyCase \<noteq> soulCase"
  using assms by auto

lemma an_addition_at_judgment_can_complete_the_recompense_of_a_person_who_already_possesses_a_spiritual_good:
  fixes before last :: "'e"
    and spiritual bodily :: "'e \<Rightarrow> bool"
  assumes "spiritual before \<and> \<not> bodily before"
      "spiritual last \<and> bodily last"
  shows "spiritual before \<and> \<not> (spiritual before \<and> bodily before) \<and> (spiritual last \<and> bodily last)"
  using assms by blast

end
