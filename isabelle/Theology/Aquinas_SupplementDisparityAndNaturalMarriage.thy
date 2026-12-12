theory Aquinas_SupplementDisparityAndNaturalMarriage
  imports Aquinas_SupplementTimingAndPenalties
begin

lemma the_scriptural_marriages_provide_counterexamples_to_an_unqualified_prohibition_across_all_periods:
  fixes joseph esther :: "'e"
    and differentWorship married :: "'e \<Rightarrow> bool"
  assumes "differentWorship joseph \<and> married joseph"
      "differentWorship esther \<and> married esther"
  shows "((\<exists> x. differentWorship x \<and> married x)) \<and> \<not> ((\<forall> x. differentWorship x \<longrightarrow> \<not> married x))"
  using assms by blast

lemma a_permission_in_deuteronomy_becomes_a_general_permission_in_the_new_law_only_if_unchanging_faith_requires_unchanged_discipline:
  fixes old newEra :: "'e"
    and permitsCase :: "'e \<Rightarrow> bool"
    and faith :: "'e \<Rightarrow> nat"
  assumes "faith old = faith newEra"
      "permitsCase old"
      "(\<forall> x y. faith x = faith y \<longrightarrow> permitsCase x \<longrightarrow> permitsCase y)"
  shows "permitsCase newEra"
  using assms by blast

lemma validity_of_a_conditional_future_promise_can_establish_present_marriage_only_if_their_time_conditions_agree:
  fixes couple :: "'e"
    and conditionalBetrothal presentUnion :: "'e \<Rightarrow> bool"
  assumes "conditionalBetrothal couple"
      "(\<forall> x. conditionalBetrothal x \<longrightarrow> presentUnion x)"
  shows "presentUnion couple"
  using assms by blast

lemma the_natural_office_of_marriage_would_omit_every_religious_ground_only_if_the_office_had_no_relevant_educational_end:
  fixes worshipDifference :: "'e"
    and opposedToNaturalOffice mayBar :: "'e \<Rightarrow> bool"
  assumes "\<not> opposedToNaturalOffice worshipDifference"
      "(\<forall> x. mayBar x \<longrightarrow> opposedToNaturalOffice x)"
  shows "\<not> mayBar worshipDifference"
  using assms by blast

lemma the_baptized_dissenter_case_refutes_a_rule_defined_only_by_difference_inwardly_believed:
  fixes couple :: "'e"
    and beliefsDiffer validUnion :: "'e \<Rightarrow> bool"
  assumes "beliefsDiffer couple \<and> validUnion couple"
  shows "\<not> ((\<forall> x. beliefsDiffer x \<longrightarrow> \<not> validUnion x))"
  using assms by blast

lemma the_light_and_darkness_argument_requires_applying_pauls_comparison_to_the_marital_partnership:
  fixes pair :: "'e"
    and fallsUnderPaulineContrast allowsClosestPartnership validUnion :: "'e \<Rightarrow> bool"
  assumes "fallsUnderPaulineContrast pair"
      "(\<forall> x. fallsUnderPaulineContrast x \<longrightarrow> \<not> allowsClosestPartnership x)"
      "(\<forall> x. validUnion x \<longrightarrow> allowsClosestPartnership x)"
  shows "\<not> validUnion pair"
  using assms by blast

lemma the_inference_from_malachis_reproach_to_invalidity_depends_on_excluding_reproach_of_a_valid_but_forbidden_union:
  fixes union :: "'e"
    and reproached valid :: "'e \<Rightarrow> bool"
  assumes "reproached union"
      "(\<forall> x. reproached x \<longrightarrow> \<not> valid x)"
  shows "\<not> valid union"
  using assms by blast

lemma a_permission_for_one_group_under_an_earlier_rule_is_consistent_with_a_prohibition_for_another_group_under_that_rule:
  fixes canaan other :: "'e"
    and oldPermission :: "'e \<Rightarrow> bool"
  assumes "\<not> oldPermission canaan \<and> oldPermission other"
  shows "((\<exists> group. oldPermission group)) \<and> \<not> ((\<forall> group. oldPermission group))"
  using assms by blast

lemma the_two_proposed_readings_of_the_captive_case_each_supply_a_condition_under_which_the_example_was_allowed:
  fixes caseAtIssue :: "'e"
    and permittedNation converts permitted :: "'e \<Rightarrow> bool"
  assumes "permittedNation caseAtIssue \<or> converts caseAtIssue"
      "(\<forall> x. permittedNation x \<longrightarrow> permitted x)"
      "(\<forall> x. converts x \<longrightarrow> permitted x)"
  shows "permitted caseAtIssue"
  using assms by blast

lemma future_agreement_compatible_with_a_betrothal_does_not_make_the_same_agreement_present_now:
  fixes current future :: "'e"
    and worshipAgrees :: "'e \<Rightarrow> bool"
  assumes "\<not> worshipAgrees current \<and> worshipAgrees future"
  shows "\<not> (worshipAgrees future \<longrightarrow> worshipAgrees current)"
  using assms by blast

datatype worship_status_in_article = WorshipStatus bool bool
fun same_baptismal_status :: "worship_status_in_article \<Rightarrow> worship_status_in_article \<Rightarrow> bool" where
 "same_baptismal_status (WorshipStatus bapt1 belief1) (WorshipStatus bapt2 belief2) = (bapt1 = bapt2)"
fun same_inward_profession :: "worship_status_in_article \<Rightarrow> worship_status_in_article \<Rightarrow> bool" where
 "same_inward_profession (WorshipStatus bapt1 belief1) (WorshipStatus bapt2 belief2) = (belief1 = belief2)"
lemma a_baptized_dissenter_and_an_unbaptized_believing_catechumen_receive_different_answers_under_the_historical_disparity_rule:
 "let believer = WorshipStatus True True; dissenter = WorshipStatus True False; catechumen = WorshipStatus False True in
  same_baptismal_status believer dissenter \<and> \<not> same_inward_profession believer dissenter \<and>
  \<not> same_baptismal_status believer catechumen \<and> same_inward_profession believer catechumen"
 by (simp add: Let_def)

lemma baptism_as_a_gateway_to_sacraments_excludes_all_marriage_only_if_every_true_marriage_must_be_received_as_a_sacrament:
  fixes couple :: "'e"
    and baptized receivesSacrament trueMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> baptized couple"
      "(\<forall> x. receivesSacrament x \<longrightarrow> baptized x)"
      "(\<forall> x. trueMarriage x \<longrightarrow> receivesSacrament x)"
  shows "\<not> trueMarriage couple"
  using assms by blast

lemma a_count_of_two_would_strengthen_an_obstacle_only_if_disparity_increased_with_the_number_of_unbaptized_parties:
  fixes one two :: "nat"
    and bars :: "nat \<Rightarrow> bool"
  assumes "one < two"
      "bars one"
      "(\<forall> i j. i < j \<longrightarrow> bars i \<longrightarrow> bars j)"
  shows "bars two"
  using assms by blast

lemma different_rites_between_two_unbaptized_partners_are_a_bar_only_under_the_legal_framework_to_which_they_are_subject:
  fixes couple :: "'e"
    and differingRites invalid :: "'e \<Rightarrow> bool"
  assumes "differingRites couple"
      "(\<forall> x. differingRites x \<longrightarrow> invalid x)"
  shows "invalid couple"
  using assms by blast

lemma a_requirement_of_chastity_in_the_full_theological_sense_would_exclude_natural_marriage_only_if_that_perfection_were_essential_to_it:
  fixes union :: "'e"
    and perfectChastity trueMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> perfectChastity union"
      "(\<forall> x. trueMarriage x \<longrightarrow> perfectChastity x)"
  shows "\<not> trueMarriage union"
  using assms by blast

lemma reading_the_gloss_as_condemning_every_single_act_would_conflict_with_the_exculpating_case_proposed_for_true_marriage:
  fixes act :: "'e"
    and sinful withinTrueMarriage :: "'e \<Rightarrow> bool"
  assumes "sinful act"
      "(\<forall> x. withinTrueMarriage x \<longrightarrow> \<not> sinful x)"
  shows "\<not> withinTrueMarriage act"
  using assms by blast

lemma pauls_use_of_wife_provides_a_case_of_an_existing_marriage_once_the_temporal_setting_of_conversion_is_supplied:
  fixes woman :: "'e"
    and calledWife existingMarriage :: "'e \<Rightarrow> bool"
  assumes "calledWife woman"
      "(\<forall> x. calledWife x \<longrightarrow> existingMarriage x)"
  shows "existingMarriage woman"
  using assms by blast

lemma a_prior_natural_office_can_be_present_without_the_additional_perfection_of_grace:
  fixes couple :: "'e"
    and naturalOffice perfectionOfGrace :: "'e \<Rightarrow> bool"
  assumes "naturalOffice couple"
      "\<not> perfectionOfGrace couple"
  shows "((\<exists> x. naturalOffice x \<and> \<not> perfectionOfGrace x)) \<and> \<not> ((\<forall> x. naturalOffice x \<longrightarrow> perfectionOfGrace x))"
  using assms by blast

lemma actual_ecclesial_celebration_is_not_required_for_the_natural_office_that_the_source_attributes_to_the_unbaptized_couple:
  fixes couple :: "'e"
    and naturalOffice actualSacramentalReception existingMarriage :: "'e \<Rightarrow> bool"
  assumes "naturalOffice couple \<and> \<not> actualSacramentalReception couple"
      "(\<forall> x. naturalOffice x \<longrightarrow> existingMarriage x)"
  shows "existingMarriage couple \<and> \<not> actualSacramentalReception couple"
  using assms by blast

lemma two_baptismal_statuses_can_differ_when_only_one_party_is_outside_and_agree_when_both_are_outside:
  fixes first second :: "bool"
  assumes "first = False"
      "second = False"
  shows "first = second \<and> first \<noteq> True"
  using assms by auto

lemma a_local_positive_rule_can_distinguish_a_mixed_rite_pair_from_an_all_licensed_case_without_invoking_ecclesiastical_jurisdiction:
  fixes couple :: "'e"
    and forbiddenLocally churchHasJurisdiction excludedByLocalLaw :: "'e \<Rightarrow> bool"
  assumes "forbiddenLocally couple"
      "\<not> churchHasJurisdiction couple"
      "(\<forall> x. forbiddenLocally x \<longrightarrow> excludedByLocalLaw x)"
  shows "excludedByLocalLaw couple \<and> \<not> churchHasJurisdiction couple"
  using assms by blast

lemma virtue_named_from_attainment_of_its_final_end_is_a_stronger_predicate_than_the_presence_of_its_particular_operation:
  fixes act :: "'e"
    and hasParticularOperation attainsFinalEnd virtueInFullSense :: "'e \<Rightarrow> bool"
  assumes "hasParticularOperation act \<and> \<not> attainsFinalEnd act"
      "(\<forall> x. virtueInFullSense x \<longrightarrow> attainsFinalEnd x)"
  shows "hasParticularOperation act \<and> \<not> virtueInFullSense act"
  using assms by blast

lemma a_particular_just_and_temperate_act_refutes_the_distributive_reading_that_every_act_of_the_person_is_sinful:
  fixes maritalAct :: "'e"
    and orderedToJusticeAndTemperance sinful :: "'e \<Rightarrow> bool"
  assumes "orderedToJusticeAndTemperance maritalAct"
      "(\<forall> x. orderedToJusticeAndTemperance x \<longrightarrow> \<not> sinful x)"
  shows "\<not> ((\<forall> x. sinful x))"
  using assms by blast

end
