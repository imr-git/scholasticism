theory Aquinas_SupplementConversionAndSharedLife
  imports Aquinas_SupplementDisparityAndNaturalMarriage
begin

lemma a_danger_excluded_at_formation_supports_mandatory_separation_only_if_the_same_rule_applies_to_existing_unions:
  fixes earlier later :: "'e"
    and risk :: "'e \<Rightarrow> nat"
    and mustAvoid :: "'e \<Rightarrow> bool"
  assumes "risk earlier \<le> risk later"
      "mustAvoid earlier"
      "(\<forall> x y. risk x \<le> risk y \<longrightarrow> mustAvoid x \<longrightarrow> mustAvoid y)"
  shows "mustAvoid later"
  using assms by blast

lemma the_decretals_direction_would_imply_universal_departure_only_if_it_applied_to_every_possible_situation_after_conversion:
  fixes household :: "'e"
    and fallsUnderDecree mayStay :: "'e \<Rightarrow> bool"
  assumes "fallsUnderDecree household"
      "(\<forall> x. fallsUnderDecree x \<longrightarrow> \<not> mayStay x)"
  shows "\<not> mayStay household"
  using assms by blast

lemma a_degree_prohibited_for_christians_applies_to_a_prebaptismal_union_only_if_the_same_law_bound_its_parties_at_formation:
  fixes first second :: "'e"
    and degree :: "'e \<Rightarrow> nat"
    and mustSeparate :: "'e \<Rightarrow> bool"
  assumes "degree first = degree second"
      "mustSeparate first"
      "(\<forall> x y. degree x = degree y \<longrightarrow> mustSeparate x \<longrightarrow> mustSeparate y)"
  shows "mustSeparate second"
  using assms by blast

lemma a_permission_to_continue_only_the_first_true_marriage_does_not_support_retention_of_every_preconversion_union:
  fixes first later :: "'e"
    and contractedUnderLocalRite trueMarriage :: "'e \<Rightarrow> bool"
  assumes "contractedUnderLocalRite first \<and> trueMarriage first"
      "contractedUnderLocalRite later \<and> \<not> trueMarriage later"
  shows "((\<exists> x. contractedUnderLocalRite x \<and> trueMarriage x)) \<and> \<not> ((\<forall> x. contractedUnderLocalRite x \<longrightarrow> trueMarriage x))"
  using assms by blast

lemma the_case_of_a_second_union_after_repudiation_challenges_treating_the_current_household_as_the_original_marriage:
  fixes first later :: "'e"
    and originalBond currentHousehold :: "'e \<Rightarrow> bool"
  assumes "originalBond first"
      "currentHousehold later \<and> \<not> originalBond later"
  shows "((\<exists> x. originalBond x)) \<and> \<not> ((\<forall> x. currentHousehold x \<longrightarrow> originalBond x))"
  using assms by blast

lemma pauline_counsel_to_remain_assumes_continuing_cohabitation_is_available_in_the_case_addressed:
  fixes household :: "'e"
    and counseledToStay permittedToStay :: "'e \<Rightarrow> bool"
  assumes "counseledToStay household"
      "(\<forall> x. counseledToStay x \<longrightarrow> permittedToStay x)"
  shows "permittedToStay household"
  using assms by blast

lemma a_change_after_a_true_marriage_cannot_nullify_it_if_later_impediments_do_not_have_retroactive_effect:
  fixes marriage :: "'e"
    and earlierValid laterDisparity destroyedByDifference :: "'e \<Rightarrow> bool"
  assumes "earlierValid marriage"
      "laterDisparity marriage"
      "(\<forall> x. earlierValid x \<longrightarrow> laterDisparity x \<longrightarrow> \<not> destroyedByDifference x)"
  shows "\<not> destroyedByDifference marriage"
  using assms by blast

lemma the_same_type_of_difference_can_exclude_a_new_union_without_annulling_one_already_formed:
  fixes ground :: "'e"
    and barsFormation dissolvesExisting :: "'e \<Rightarrow> bool"
  assumes "barsFormation ground \<and> \<not> dissolvesExisting ground"
  shows "\<not> ((\<forall> x. barsFormation x \<longrightarrow> dissolvesExisting x))"
  using assms by blast

lemma a_period_specific_estimate_of_conversion_changes_the_scope_the_author_assigns_to_the_decree:
  fixes earlier later :: "'e"
    and hopeWithoutPromise permissionWithoutPromise :: "'e \<Rightarrow> bool"
  assumes "hopeWithoutPromise earlier \<and> \<not> hopeWithoutPromise later"
      "(\<forall> x. permissionWithoutPromise x \<longleftrightarrow> hopeWithoutPromise x)"
  shows "permissionWithoutPromise earlier \<and> \<not> permissionWithoutPromise later"
  using assms by blast

lemma the_answer_distinguishes_a_degree_the_author_attributes_to_divine_law_from_one_fixed_only_by_an_ecclesial_statute:
  fixes divineDegree ecclesialDegree :: "'e"
    and previouslyBinding mayContinue :: "'e \<Rightarrow> bool"
  assumes "previouslyBinding divineDegree \<and> \<not> previouslyBinding ecclesialDegree"
      "(\<forall> x. previouslyBinding x \<longrightarrow> \<not> mayContinue x)"
      "mayContinue ecclesialDegree"
  shows "\<not> mayContinue divineDegree \<and> mayContinue ecclesialDegree"
  using assms by blast

lemma the_sources_exclusivity_premise_and_the_first_valid_bond_rule_out_other_simultaneous_wives:
  fixes first later :: "'e"
    and earlierWife :: "'e \<Rightarrow> bool"
  assumes "earlierWife first"
      "first \<noteq> later"
      "(\<forall> x y. earlierWife x \<longrightarrow> earlierWife y \<longrightarrow> x = y)"
  shows "\<not> earlierWife later"
  using assms by blast

lemma a_first_qualifying_bond_surviving_repudiation_excludes_treating_the_subsequent_union_as_the_original_one:
  fixes first later :: "'e"
    and continuingSpouse :: "'e \<Rightarrow> bool"
  assumes "continuingSpouse first"
      "first \<noteq> later"
      "(\<forall> x y. continuingSpouse x \<longrightarrow> continuingSpouse y \<longrightarrow> x = y)"
  shows "\<not> continuingSpouse later"
  using assms by blast

lemma a_servitude_status_preserved_after_conversion_transfers_to_marital_obligations_only_on_a_common_ordering_of_bonds:
  fixes servitude marriage :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and preserved :: "'e \<Rightarrow> bool"
  assumes "strength servitude < strength marriage"
      "preserved servitude"
      "(\<forall> x y. strength x < strength y \<longrightarrow> preserved x \<longrightarrow> preserved y)"
  shows "preserved marriage"
  using assms by blast

lemma a_prior_right_would_exclude_unilateral_release_if_its_full_extent_were_invariant_through_conversion:
  fixes wife :: "'e"
    and holdsRight deprivedWithoutConsent permittedDeparture :: "'e \<Rightarrow> bool"
  assumes "holdsRight wife"
      "(\<forall> x. holdsRight x \<longrightarrow> deprivedWithoutConsent x)"
      "(\<forall> x. deprivedWithoutConsent x \<longrightarrow> \<not> permittedDeparture x)"
  shows "\<not> permittedDeparture wife"
  using assms by blast

lemma knowing_a_previous_status_controls_the_new_case_only_if_servitude_and_worship_disparity_both_operate_by_error:
  fixes knownServitude knownReligion :: "'e"
    and knownAtContract permitsDeparture :: "'e \<Rightarrow> bool"
  assumes "knownAtContract knownServitude \<and> knownAtContract knownReligion"
      "\<not> permitsDeparture knownServitude"
      "(\<forall> x y. knownAtContract x \<longrightarrow> knownAtContract y \<longrightarrow> \<not> permitsDeparture x \<longrightarrow> \<not> permitsDeparture y)"
  shows "\<not> permitsDeparture knownReligion"
  using assms by blast

lemma a_duty_to_the_child_would_exclude_departure_if_departure_necessarily_placed_the_child_in_the_situation_the_author_feared:
  fixes household :: "'e"
    and childWouldBeAtRisk permittedDeparture :: "'e \<Rightarrow> bool"
  assumes "childWouldBeAtRisk household"
      "(\<forall> x. childWouldBeAtRisk x \<longrightarrow> \<not> permittedDeparture x)"
  shows "\<not> permittedDeparture household"
  using assms by blast

lemma the_adultery_analogy_transfers_a_preexisting_restriction_only_if_penance_and_baptism_leave_the_same_status:
  fixes penance baptism :: "'e"
    and canDepart :: "'e \<Rightarrow> bool"
  assumes "\<not> canDepart penance"
      "canDepart baptism \<longrightarrow> canDepart penance"
  shows "\<not> canDepart baptism"
  using assms by blast

lemma the_author_reads_pauls_counsel_as_allowing_a_choice_distinct_from_a_command_to_continue:
  fixes couple :: "'e"
    and counseledToRemain boundToRemain :: "'e \<Rightarrow> bool"
  assumes "counseledToRemain couple \<and> \<not> boundToRemain couple"
  shows "\<not> ((\<forall> x. counseledToRemain x \<longrightarrow> boundToRemain x))"
  using assms by blast

lemma a_comparison_with_adultery_supports_release_from_cohabitation_only_if_the_two_cases_share_the_relevant_ground:
  fixes bodily spiritual :: "'e"
    and severity :: "'e \<Rightarrow> nat"
    and mayLeaveSharedLife :: "'e \<Rightarrow> bool"
  assumes "severity bodily < severity spiritual"
      "mayLeaveSharedLife bodily"
      "(\<forall> x y. severity x < severity y \<longrightarrow> mayLeaveSharedLife x \<longrightarrow> mayLeaveSharedLife y)"
  shows "mayLeaveSharedLife spiritual"
  using assms by blast

lemma a_partnership_and_a_relation_the_historical_source_treats_as_possession_do_not_have_the_same_basis_for_continuing_obligation:
  fixes marriage servitude :: "'e"
    and partnership treatedAsPossession :: "'e \<Rightarrow> bool"
  assumes "partnership marriage \<and> \<not> treatedAsPossession marriage"
      "treatedAsPossession servitude"
  shows "((\<exists> x. partnership x \<and> \<not> treatedAsPossession x)) \<and> ((\<exists> x. treatedAsPossession x))"
  using assms by blast

lemma a_right_expressly_limited_to_the_earlier_mode_of_life_no_longer_obliges_under_the_authors_transition_premise:
  fixes afterBaptism :: "'e"
    and previousLife obligationInForce :: "'e \<Rightarrow> bool"
  assumes "\<not> previousLife afterBaptism"
      "(\<forall> x. obligationInForce x \<longrightarrow> previousLife x)"
  shows "\<not> obligationInForce afterBaptism"
  using assms by blast

lemma the_alternative_in_reply_two_assigns_the_loss_to_the_refusing_spouse_under_the_sources_own_fault_premise:
 assumes "culpablyRefuses spouse" "\<forall>x. culpablyRefuses x \<longrightarrow> occasionForLoss x"
 shows "\<exists>x. culpablyRefuses x \<and> occasionForLoss x"
 using assms by blast

lemma the_previous_rules_for_known_servitude_and_for_baptismal_disparity_have_different_conditions:
  fixes status worship :: "'e"
    and excludedWhenKnown excludedWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "\<not> excludedWhenKnown status \<and> excludedWhenUnknown status"
      "excludedWhenKnown worship \<and> excludedWhenUnknown worship"
  shows "((\<exists> x. excludedWhenUnknown x \<and> \<not> excludedWhenKnown x)) \<and> ((\<exists> x. excludedWhenUnknown x \<and> excludedWhenKnown x))"
  using assms by blast

lemma the_authors_custody_proposal_distinguishes_a_child_of_mature_age_from_a_minor:
  fixes grown minor :: "'e"
    and freeToChoose assignedToBeliever :: "'e \<Rightarrow> bool"
  assumes "freeToChoose grown"
      "\<not> freeToChoose minor \<and> assignedToBeliever minor"
  shows "((\<exists> x. freeToChoose x)) \<and> ((\<exists> x. assignedToBeliever x \<and> \<not> freeToChoose x))"
  using assms by blast

lemma the_specific_transition_to_a_new_life_attributed_to_baptism_is_absent_from_penance_in_this_comparison:
  fixes penance baptism :: "'e"
    and newLifeTransition :: "'e \<Rightarrow> bool"
  assumes "\<not> newLifeTransition penance \<and> newLifeTransition baptism"
  shows "penance \<noteq> baptism"
  using assms by auto

end
