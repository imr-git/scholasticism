theory Aquinas_SupplementKinshipLawAndTime
  imports Aquinas_SupplementKinshipPathsAndDegrees
begin

lemma the_eve_example_would_defeat_every_lesser_bar_only_with_a_single_ordered_measure_of_relevant_kinship:
  fixes firstPair :: "'e"
    and closeness :: "'e \<Rightarrow> nat"
    and permitted :: "'e \<Rightarrow> bool"
  assumes "permitted firstPair"
      "(\<forall> p. closeness p \<le> closeness firstPair)"
      "(\<forall> x y. closeness x \<le> closeness y \<longrightarrow> permitted y \<longrightarrow> permitted x)"
  shows "(\<forall> p. permitted p)"
  using assms by blast

lemma a_counterexample_of_conduct_refutes_an_invariant_rule_only_if_every_community_observes_the_rule_it_has:
  fixes population :: "'e"
    and observesRule subjectToRule :: "'e \<Rightarrow> bool"
  assumes "\<not> observesRule population"
      "(\<forall> x. subjectToRule x \<longrightarrow> observesRule x)"
  shows "\<not> ((\<forall> x. subjectToRule x))"
  using assms by blast

lemma the_comparison_with_animal_conduct_presupposes_an_identical_rule_for_every_species:
  fixes animal human :: "'e"
    and practicePermitted :: "'e \<Rightarrow> bool"
  assumes "practicePermitted animal"
      "(\<forall> x y. practicePermitted x \<longrightarrow> practicePermitted y)"
  shows "practicePermitted human"
  using assms by blast

lemma the_absence_of_every_conflict_with_a_marital_good_would_remove_an_end_based_ground_of_prohibition:
  fixes pair :: "'e"
    and conflictsWithGood barred :: "'e \<Rightarrow> bool"
  assumes "\<not> conflictsWithGood pair"
      "(\<forall> x. barred x \<longrightarrow> conflictsWithGood x)"
  shows "\<not> barred pair"
  using assms by blast

lemma kinship_proximity_would_always_favor_marriage_only_if_bonds_of_different_kinds_reinforced_one_another:
  fixes pair :: "'e"
    and alreadyClose fitForMarriage :: "'e \<Rightarrow> bool"
  assumes "alreadyClose pair"
      "(\<forall> x. alreadyClose x \<longrightarrow> fitForMarriage x)"
  shows "fitForMarriage pair"
  using assms by blast

lemma the_contrary_from_gregory_requires_its_empirical_premise_about_the_good_of_children:
  fixes pair :: "'e"
    and hindersOffspring naturallyExcluded :: "'e \<Rightarrow> bool"
  assumes "hindersOffspring pair"
      "(\<forall> x. hindersOffspring x \<longrightarrow> naturallyExcluded x)"
  shows "naturallyExcluded pair"
  using assms by blast

lemma the_reading_of_leaving_ones_parents_depends_on_an_exegetical_choice_between_household_and_marital_relations:
  fixes departure :: "'e"
    and householdSeparation excludesParentalMarriage :: "'e \<Rightarrow> bool"
  assumes "householdSeparation departure \<or> excludesParentalMarriage departure"
      "\<not> householdSeparation departure"
  shows "excludesParentalMarriage departure"
  using assms by blast

datatype ground_of_kinship_restriction =
  NaturalParentalRelation | RevealedHouseholdRule | PositiveExtendedDegree
datatype end_in_kinship_argument = UpbringingEnd | RestraintEnd | NewFriendshipEnd
fun ground_appeals_to :: "ground_of_kinship_restriction \<Rightarrow> end_in_kinship_argument" where
  "ground_appeals_to NaturalParentalRelation = UpbringingEnd" |
  "ground_appeals_to RevealedHouseholdRule = RestraintEnd" |
  "ground_appeals_to PositiveExtendedDegree = NewFriendshipEnd"
lemma the_three_grounds_of_the_kinship_rules_correspond_to_three_different_ends_assigned_to_marriage:
  assumes "ground_appeals_to x = ground_appeals_to y"
  shows "x = y"
  using assms by (cases x; cases y; simp)

lemma material_origin_in_adam_and_the_absence_of_natural_generation_distinguish_eve_from_a_daughter:
  fixes eve :: "'e"
    and materialFromAdam naturallyGeneratedByAdam hisDaughter :: "'e \<Rightarrow> bool"
  assumes "materialFromAdam eve"
      "\<not> naturallyGeneratedByAdam eve"
      "(\<forall> x. hisDaughter x \<longrightarrow> naturallyGeneratedByAdam x)"
  shows "materialFromAdam eve \<and> \<not> hisDaughter eve"
  using assms by blast

lemma failure_to_observe_a_rule_and_being_under_it_are_jointly_possible_in_the_authors_account_of_obscured_practical_judgment:
  fixes community :: "'e"
    and normApplies observes obscuredPracticalJudgment :: "'e \<Rightarrow> bool"
  assumes "normApplies community"
      "obscuredPracticalJudgment community \<and> \<not> observes community"
  shows "((\<exists> x. normApplies x \<and> \<not> observes x)) \<and> \<not> ((\<forall> x. normApplies x \<longrightarrow> observes x))"
  using assms by blast

lemma common_sexual_reproduction_is_compatible_with_different_durations_of_parental_reverence_in_the_authors_comparison:
  fixes human animal :: "'e"
    and reproduces lifelongParentalReverence :: "'e \<Rightarrow> bool"
  assumes "reproduces human \<and> reproduces animal"
      "lifelongParentalReverence human \<and> \<not> lifelongParentalReverence animal"
  shows "((\<exists> x. reproduces x \<and> lifelongParentalReverence x)) \<and> ((\<exists> x. reproduces x \<and> \<not> lifelongParentalReverence x))"
  using assms by blast

lemma two_kinds_of_union_need_not_be_jointly_instantiable_even_under_the_objectors_example_of_closeness:
  fixes x :: "'e"
    and similar :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a b. similar a b \<longrightarrow> a \<noteq> b)"
  shows "\<not> similar x x"
  using assms by blast

lemma absence_of_a_directly_revealed_prohibition_yields_divine_union_only_with_the_objectors_extra_premise:
  fixes pair :: "'e"
    and expresslyForbidden divinelyJoined maySeparate :: "'e \<Rightarrow> bool"
  assumes "\<not> expresslyForbidden pair"
      "(\<forall> x. \<not> expresslyForbidden x \<longrightarrow> divinelyJoined x)"
      "(\<forall> x. divinelyJoined x \<longrightarrow> \<not> maySeparate x)"
  shows "\<not> maySeparate pair"
  using assms by blast

lemma the_absence_of_an_ecclesial_bar_to_baptism_transfers_to_marriage_only_on_an_assumed_uniformity_of_sacramental_regulation:
  fixes baptism marriage :: "'e"
    and ecclesialCapacityRule :: "'e \<Rightarrow> bool"
  assumes "\<not> ecclesialCapacityRule baptism"
      "ecclesialCapacityRule marriage \<longrightarrow> ecclesialCapacityRule baptism"
  shows "\<not> ecclesialCapacityRule marriage"
  using assms by blast

lemma invariance_of_a_natural_relationship_would_fix_legal_eligibility_only_if_every_degree_had_an_invariable_natural_effect:
  fixes pair :: "'e"
    and relatedAtBothTimes barredAtFirst barredAtSecond :: "'e \<Rightarrow> bool"
  assumes "relatedAtBothTimes pair"
      "barredAtFirst pair"
      "(\<forall> x. relatedAtBothTimes x \<longrightarrow> barredAtFirst x \<longrightarrow> barredAtSecond x)"
  shows "barredAtSecond pair"
  using assms by blast

lemma rejecting_numerical_analogies_would_undermine_the_statute_only_if_they_were_its_only_possible_ground:
  fixes statute :: "'e"
    and onlyNumerical sufficientReason validRule :: "'e \<Rightarrow> bool"
  assumes "onlyNumerical statute"
      "(\<forall> x. onlyNumerical x \<longrightarrow> \<not> sufficientReason x)"
      "(\<forall> x. validRule x \<longrightarrow> sufficientReason x)"
  shows "\<not> validRule statute"
  using assms by blast

lemma unchanging_ends_would_imply_unchanging_limits_only_if_no_other_circumstance_were_relevant:
  fixes earlier later :: "'e"
    and ends :: "'e \<Rightarrow> 'f"
    and limit :: "'e \<Rightarrow> nat"
  assumes "ends earlier = ends later"
      "(\<forall> x y. ends x = ends y \<longrightarrow> limit x = limit y)"
  shows "limit earlier = limit later"
  using assms by blast

lemma a_single_contract_would_receive_incompatible_verdicts_if_every_subsequent_statute_were_retroactive:
  fixes contract :: "'e"
    and validAtFormation validLater :: "'e \<Rightarrow> bool"
  assumes "validAtFormation contract"
      "\<not> validLater contract"
      "(\<forall> x. validAtFormation x \<longleftrightarrow> validLater x)"
  shows "False"
  using assms by blast

lemma imitation_of_old_law_fixes_the_avuncular_asymmetry_only_if_the_later_rule_repeats_each_earlier_determination:
  fixes aunt niece :: "'e"
    and oldBar newBar :: "'e \<Rightarrow> bool"
  assumes "oldBar aunt \<and> \<not> oldBar niece"
      "(\<forall> x. newBar x \<longleftrightarrow> oldBar x)"
  shows "newBar aunt \<and> \<not> newBar niece"
  using assms by blast

lemma accepting_the_authority_claim_applies_a_positive_precept_even_where_the_old_law_did_not_specify_the_degree:
  fixes degree :: "'e"
    and commandedByChurch barredByOldLaw binding :: "'e \<Rightarrow> bool"
  assumes "commandedByChurch degree"
      "\<not> barredByOldLaw degree"
      "(\<forall> x. commandedByChurch x \<longrightarrow> binding x)"
  shows "binding degree \<and> \<not> barredByOldLaw degree"
  using assms by blast

lemma the_comparison_with_former_civil_law_presupposes_a_transfer_of_jurisdiction_over_the_determination_of_degrees:
  fixes earlierCivil laterEcclesial :: "'e"
    and governsMarriage mayDetermineDegrees :: "'e \<Rightarrow> bool"
  assumes "governsMarriage earlierCivil \<and> mayDetermineDegrees earlierCivil"
      "governsMarriage laterEcclesial"
      "(\<forall> x y. governsMarriage x \<longrightarrow> mayDetermineDegrees x \<longrightarrow> governsMarriage y \<longrightarrow> mayDetermineDegrees y)"
  shows "mayDetermineDegrees laterEcclesial"
  using assms by blast

lemma the_obligation_assigned_to_an_ecclesial_precept_can_block_the_objectors_inference_to_divine_joining:
  fixes pair :: "'e"
    and violatesEcclesialPrecept violatesBindingPrecept divinelyJoined :: "'e \<Rightarrow> bool"
  assumes "violatesEcclesialPrecept pair"
      "(\<forall> x. violatesEcclesialPrecept x \<longrightarrow> violatesBindingPrecept x)"
      "(\<forall> x. divinelyJoined x \<longrightarrow> \<not> violatesBindingPrecept x)"
  shows "\<not> divinelyJoined pair"
  using assms by blast

lemma the_additional_character_of_marriage_as_a_contract_and_office_supplies_a_basis_for_different_regulation:
  fixes marriage baptism :: "'e"
    and sacrament regulatedAsOffice :: "'e \<Rightarrow> bool"
  assumes "sacrament marriage \<and> regulatedAsOffice marriage"
      "sacrament baptism \<and> \<not> regulatedAsOffice baptism"
  shows "((\<exists> x. sacrament x \<and> regulatedAsOffice x)) \<and> \<not> ((\<forall> x. sacrament x \<longrightarrow> regulatedAsOffice x))"
  using assms by blast

lemma a_stable_degree_of_five_can_change_its_prospective_eligibility_when_a_seven_degree_limit_becomes_four:
  fixes degree :: "nat"
  assumes "degree = 5"
  shows "degree \<le> 7 \<and> \<not> degree \<le> 4"
  using assms by simp

lemma a_numerical_correspondence_classed_as_fitting_does_not_itself_prove_a_necessary_causal_explanation:
  fixes analogy :: "'e"
    and fitting necessitates :: "'e \<Rightarrow> bool"
  assumes "fitting analogy \<and> \<not> necessitates analogy"
  shows "\<not> ((\<forall> x. fitting x \<longrightarrow> necessitates x))"
  using assms by blast

lemma a_change_in_the_balance_of_enforcement_cost_and_extended_friendship_can_change_the_case_for_a_degree_limit:
  fixes earlier later :: "'e"
    and benefit difficulty :: "'e \<Rightarrow> nat"
  assumes "difficulty earlier < benefit earlier"
      "benefit later \<le> difficulty later"
  shows "((\<exists> t. difficulty t < benefit t)) \<and> \<not> ((\<forall> t. difficulty t < benefit t))"
  using assms by (meson leD)

datatype dated_marriage_attempt = DatedMarriageAttempt nat nat
fun clears_degree_rule :: "dated_marriage_attempt \<Rightarrow> bool" where
 "clears_degree_rule (DatedMarriageAttempt collateralDegree limitAtContract) = (limitAtContract < collateralDegree)"
fun initial_degree_limit :: "dated_marriage_attempt \<Rightarrow> nat" where
 "initial_degree_limit (DatedMarriageAttempt collateralDegree limitAtContract) = limitAtContract"
lemma a_change_of_statute_changes_a_fresh_fifth_degree_contract_without_changing_the_original_contract:
 "clears_degree_rule (DatedMarriageAttempt 5 4) \<and> \<not> clears_degree_rule (DatedMarriageAttempt 5 7) \<and>
  (\<forall>laterLimit. initial_degree_limit (DatedMarriageAttempt 5 4) = 4 \<and>
    (clears_degree_rule (DatedMarriageAttempt 5 laterLimit) \<longleftrightarrow> laterLimit < 5))"
 by simp

lemma equal_barriers_for_avuncular_relatives_follow_from_a_threshold_met_on_both_sides_of_the_authors_friendship_comparison:
  fixes uncle nephew :: "'e"
    and concern :: "'e \<Rightarrow> nat"
    and threshold :: "nat"
  assumes "threshold \<le> concern uncle"
      "concern uncle \<le> concern nephew"
  shows "threshold \<le> concern uncle \<and> threshold \<le> concern nephew"
  using assms by arith

end
