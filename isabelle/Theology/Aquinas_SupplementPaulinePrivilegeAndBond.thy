theory Aquinas_SupplementPaulinePrivilegeAndBond
  imports Aquinas_SupplementConversionAndSharedLife
begin

lemma the_original_wifes_living_bond_excludes_a_new_marriage_if_the_first_bond_is_assumed_unconditionally_permanent:
  fixes marriage :: "'e"
    and originallyTrue continues newMarriage :: "'e \<Rightarrow> bool"
  assumes "originallyTrue marriage"
      "(\<forall> x. originallyTrue x \<longrightarrow> continues x)"
      "(\<forall> x. continues x \<longrightarrow> \<not> newMarriage x)"
  shows "\<not> newMarriage marriage"
  using assms by blast

lemma if_a_later_offense_cannot_destroy_a_bond_it_does_not_follow_without_an_extra_premise_that_it_cannot_remove_an_obstacle_to_future_remarriage:
  fixes act :: "'e"
    and dissolvesBond allowsNewMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> dissolvesBond act"
      "(\<forall> x. allowsNewMarriage x \<longrightarrow> dissolvesBond x)"
  shows "\<not> allowsNewMarriage act"
  using assms by blast

lemma a_symmetric_bond_excludes_unequal_further_permissions_only_if_holding_the_bond_is_their_only_source:
  fixes convert spouse :: "'e"
    and permittedNewUnion :: "'e \<Rightarrow> bool"
  assumes "\<not> permittedNewUnion spouse"
      "permittedNewUnion convert \<longrightarrow> permittedNewUnion spouse"
  shows "\<not> permittedNewUnion convert"
  using assms by blast

lemma the_objection_from_a_more_favored_vow_requires_the_vow_and_new_marriage_to_stand_under_the_same_conditions:
  fixes vow newUnion :: "'e"
    and favored :: "'e \<Rightarrow> nat"
    and permitted :: "'e \<Rightarrow> bool"
  assumes "favored newUnion < favored vow"
      "\<not> permitted vow"
      "(\<forall> x y. favored x < favored y \<longrightarrow> permitted x \<longrightarrow> permitted y)"
  shows "\<not> permitted newUnion"
  using assms by blast

lemma restoration_of_an_inheritance_yields_restoration_of_the_former_marriage_only_if_the_two_underlying_bonds_persist_alike:
  fixes inheritance marriage :: "'e"
    and restoredAfterConversion :: "'e \<Rightarrow> bool"
  assumes "restoredAfterConversion inheritance"
      "restoredAfterConversion inheritance \<longrightarrow> restoredAfterConversion marriage"
  shows "restoredAfterConversion marriage"
  using assms by blast

lemma lack_of_ratification_makes_dissolution_possible_under_the_contrarys_rule_without_by_itself_marking_the_bond_as_already_dissolved:
  fixes marriage :: "'e"
    and ratified canBeDissolved :: "'e \<Rightarrow> bool"
  assumes "\<not> ratified marriage"
      "(\<forall> x. \<not> ratified x \<longrightarrow> canBeDissolved x)"
  shows "canBeDissolved marriage"
  using assms by blast

lemma when_both_shared_life_and_a_new_union_are_excluded_the_remaining_alternative_in_the_contrary_is_continence:
  fixes cohabit newUnion continence :: "bool"
  assumes "\<not> cohabit"
      "\<not> newUnion"
      "cohabit \<or> newUnion \<or> continence"
  shows "continence"
  using assms by blast

datatype pauline_case_event = PeacefulDeparture | HostileDeparture | OtherConvertsBeforeNewMarriage | QualifyingNewMarriage
datatype pauline_bond_assessment = PaulineBondAssessment bool bool bool
fun pauline_assessment :: "pauline_case_event \<Rightarrow> pauline_bond_assessment" where
 "pauline_assessment PeacefulDeparture = PaulineBondAssessment True False False" |
 "pauline_assessment HostileDeparture = PaulineBondAssessment True True False" |
 "pauline_assessment OtherConvertsBeforeNewMarriage = PaulineBondAssessment True False True" |
 "pauline_assessment QualifyingNewMarriage = PaulineBondAssessment False False False"
lemma opportunity_to_remarry_and_termination_of_the_first_bond_arise_at_different_stages_of_the_pauline_case:
 "pauline_assessment PeacefulDeparture = PaulineBondAssessment True False False \<and>
  pauline_assessment HostileDeparture = PaulineBondAssessment True True False \<and>
  pauline_assessment OtherConvertsBeforeNewMarriage = PaulineBondAssessment True False True \<and>
  pauline_assessment QualifyingNewMarriage = PaulineBondAssessment False False False"
 by simp

lemma the_sources_priority_rule_applies_to_a_stronger_bond_only_where_the_two_bonds_conflict:
  fixes first later :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and incompatible displaces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "strength first < strength later"
      "incompatible later first"
      "(\<forall> x y. strength y < strength x \<longrightarrow> incompatible x y \<longrightarrow> displaces x y)"
  shows "displaces later first"
  using assms by blast

lemma a_bond_ended_for_both_parties_is_compatible_with_a_separate_penalty_affecting_only_one:
  fixes first second :: "'e"
    and stillHeldByOriginalBond separatePenalty :: "'e \<Rightarrow> bool"
  assumes "\<not> stillHeldByOriginalBond first \<and> \<not> stillHeldByOriginalBond second"
      "separatePenalty second"
      "\<not> separatePenalty first"
  shows "(\<not> stillHeldByOriginalBond first \<and> \<not> stillHeldByOriginalBond second) \<and> (separatePenalty second \<and> \<not> separatePenalty first)"
  using assms by blast

lemma absence_of_a_reasonable_hope_and_a_prior_request_are_both_required_for_the_allowed_course_toward_orders_in_this_reply:
  fixes caseAtIssue :: "'e"
    and hope priorRequest mayEnterOrders :: "'e \<Rightarrow> bool"
  assumes "\<not> hope caseAtIssue"
      "priorRequest caseAtIssue"
      "(\<forall> x. \<not> hope x \<longrightarrow> priorRequest x \<longrightarrow> mayEnterOrders x)"
  shows "mayEnterOrders caseAtIssue"
  using assms by blast

lemma paternity_surviving_a_worship_difference_and_a_marriage_dissolved_on_the_specified_event_cannot_support_a_uniform_restoration_rule:
  fixes paternity marriage :: "'e"
    and remains :: "'e \<Rightarrow> bool"
  assumes "remains paternity"
      "\<not> remains marriage"
  shows "paternity \<noteq> marriage"
  using assms by auto

lemma a_more_direct_offense_against_one_matrimonial_end_transfers_a_power_to_dissolve_only_if_all_ends_rank_the_same_way:
  fixes adultery lossOfFaith :: "'e"
    and directness :: "'e \<Rightarrow> nat"
    and canDissolve :: "'e \<Rightarrow> bool"
  assumes "directness lossOfFaith < directness adultery"
      "canDissolve lossOfFaith"
      "(\<forall> x y. directness x < directness y \<longrightarrow> canDissolve x \<longrightarrow> canDissolve y)"
  shows "canDissolve adultery"
  using assms by blast

lemma an_analogical_name_extends_the_same_effect_to_every_sin_only_if_the_name_is_used_univocally_for_that_effect:
  fixes wrong lossOfFaith :: "'e"
    and namedSpiritualFornication canDissolve :: "'e \<Rightarrow> bool"
  assumes "namedSpiritualFornication wrong \<and> namedSpiritualFornication lossOfFaith"
      "canDissolve lossOfFaith"
      "(\<forall> x y. namedSpiritualFornication x \<longrightarrow> namedSpiritualFornication y \<longrightarrow> canDissolve x \<longrightarrow> canDissolve y)"
  shows "canDissolve wrong"
  using assms by blast

lemma the_gloss_on_a_stumbling_block_reaches_separation_for_every_fault_only_if_every_fault_is_a_sufficient_danger_to_the_spouse:
  fixes fault :: "'e"
    and occasionsGraveDanger permitsWithdrawal :: "'e \<Rightarrow> bool"
  assumes "occasionsGraveDanger fault"
      "(\<forall> x. occasionsGraveDanger x \<longrightarrow> permitsWithdrawal x)"
  shows "permitsWithdrawal fault"
  using assms by blast

lemma calling_avarice_idolatry_transfers_the_marital_result_only_if_the_same_feature_explains_it_in_both:
  fixes avarice idolatry :: "'e"
    and calledIdolatry permitsSeparation :: "'e \<Rightarrow> bool"
  assumes "calledIdolatry avarice \<and> calledIdolatry idolatry"
      "permitsSeparation idolatry"
      "(\<forall> x y. calledIdolatry x \<longrightarrow> calledIdolatry y \<longrightarrow> permitsSeparation x \<longrightarrow> permitsSeparation y)"
  shows "permitsSeparation avarice"
  using assms by blast

lemma lombards_broader_wording_supports_the_objection_only_if_it_is_read_as_applying_to_an_existing_marriage:
  fixes passage :: "'e"
    and speaksOfLaterWrong appliesToEstablishedMarriage permitsRelease :: "'e \<Rightarrow> bool"
  assumes "speaksOfLaterWrong passage"
      "appliesToEstablishedMarriage passage"
      "(\<forall> x. speaksOfLaterWrong x \<longrightarrow> appliesToEstablishedMarriage x \<longrightarrow> permitsRelease x)"
  shows "permitsRelease passage"
  using assms by blast

lemma a_restrictive_reading_of_the_exceptive_clause_in_matthew_excludes_unrelated_faults_as_sufficient_ground:
  fixes otherFault :: "'e"
    and fallsUnderException mayDismiss :: "'e \<Rightarrow> bool"
  assumes "\<not> fallsUnderException otherFault"
      "(\<forall> x. mayDismiss x \<longrightarrow> fallsUnderException x)"
  shows "\<not> mayDismiss otherFault"
  using assms by blast

lemma a_rule_admitting_every_fault_would_make_every_faulty_household_eligible_for_separation:
  fixes faultyHouseholds eligibleHouseholds commonThreshold :: "nat"
  assumes "commonThreshold < faultyHouseholds"
      "faultyHouseholds \<le> eligibleHouseholds"
  shows "commonThreshold < eligibleHouseholds"
  using assms by arith

datatype marital_offense_as_classified = BodilyAdultery | PersistingDisparity | OtherMaritalOffense
fun ends_bond_in_article :: "bool \<Rightarrow> bool \<Rightarrow> marital_offense_as_classified \<Rightarrow> bool" where
 "ends_bond_in_article ratified later PersistingDisparity = (\<not> ratified \<and> later)" |
 "ends_bond_in_article ratified later BodilyAdultery = False" |
 "ends_bond_in_article ratified later OtherMaritalOffense = False"
lemma a_ratified_bond_persists_while_the_nonratified_case_requires_persisting_disparity_and_an_actual_new_marriage:
 "(\<forall>later ground. \<not> ends_bond_in_article True later ground) \<and>
   \<not> ends_bond_in_article False False PersistingDisparity \<and> ends_bond_in_article False True PersistingDisparity \<and>
   (\<forall>ratified later. \<not> ends_bond_in_article ratified later BodilyAdultery)"
 by (simp; metis marital_offense_as_classified.exhaust ends_bond_in_article.simps)

lemma an_offenses_rank_against_marriage_as_a_natural_office_need_not_match_its_rank_against_the_marriage_as_sacrament:
  fixes adultery unbelief :: "'e"
    and againstNaturalOffice againstSacrament :: "'e \<Rightarrow> nat"
  assumes "againstNaturalOffice unbelief < againstNaturalOffice adultery"
      "againstSacrament adultery < againstSacrament unbelief"
  shows "\<not> ((\<forall> x y. againstNaturalOffice x < againstNaturalOffice y \<longrightarrow> againstSacrament x \<le> againstSacrament y))"
  using assms by (meson leD)

lemma a_broad_figurative_usage_of_fornication_does_not_imply_all_named_offenses_directly_oppose_the_initial_bond_of_faith:
  fixes distant direct :: "'e"
    and namedFiguratively directlyOpposesFaith :: "'e \<Rightarrow> bool"
  assumes "namedFiguratively distant \<and> \<not> directlyOpposesFaith distant"
      "directlyOpposesFaith direct"
  shows "((\<exists> x. directlyOpposesFaith x)) \<and> \<not> ((\<forall> x. namedFiguratively x \<longrightarrow> directlyOpposesFaith x))"
  using assms by blast

lemma a_credible_and_serious_occasion_of_harm_can_ground_temporary_withdrawal_on_the_authors_reading:
  fixes relationship :: "'e"
    and graveOccasion reasonablyFeared mayWithdraw :: "'e \<Rightarrow> bool"
  assumes "graveOccasion relationship \<and> reasonablyFeared relationship"
      "(\<forall> x. graveOccasion x \<longrightarrow> reasonablyFeared x \<longrightarrow> mayWithdraw x)"
  shows "mayWithdraw relationship"
  using assms by blast

lemma shared_service_to_a_creature_does_not_place_avarice_in_the_same_faculty_as_the_intellectual_defect_named_in_unbelief:
  fixes avarice idolatry :: "'e"
    and servesCreature intellectualDefect :: "'e \<Rightarrow> bool"
  assumes "servesCreature avarice \<and> servesCreature idolatry"
      "\<not> intellectualDefect avarice \<and> intellectualDefect idolatry"
  shows "((\<exists> x. servesCreature x \<and> intellectualDefect x)) \<and> ((\<exists> x. servesCreature x \<and> \<not> intellectualDefect x))"
  using assms by blast

lemma a_later_ground_that_ends_betrothal_does_not_by_that_fact_dissolve_an_existing_marriage:
  fixes fault :: "'e"
    and breaksPromise dissolvesMarriage :: "'e \<Rightarrow> bool"
  assumes "breaksPromise fault \<and> \<not> dissolvesMarriage fault"
  shows "\<not> ((\<forall> x. breaksPromise x \<longrightarrow> dissolvesMarriage x))"
  using assms by blast

end
