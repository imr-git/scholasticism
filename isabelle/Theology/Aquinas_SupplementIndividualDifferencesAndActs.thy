theory Aquinas_SupplementIndividualDifferencesAndActs
  imports Aquinas_SupplementMaturityAndMeasure
begin

lemma the_masculine_reading_of_ephesians_would_exclude_every_other_sex_only_if_mature_person_implied_male:
  fixes described male :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. described x"
    "\<forall> x. described x \<longrightarrow> male x"
  shows "\<not> (\<exists> x. \<not> male x)"
  using assms by auto

lemma the_cessation_of_prelacy_excludes_female_resurrection_only_given_a_permanent_subordination_premise:
  fixes female underRule :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. \<not> underRule x"
    "\<forall> x. female x \<longrightarrow> underRule x"
  shows "\<forall> x. \<not> female x"
  using assms by auto

lemma the_objection_from_generation_needs_the_identification_of_particular_and_universal_intention:
  fixes femaleKind :: "'kind"
    and unintended excluded :: "'kind \<Rightarrow> bool"
    and errorOfSpecies :: "'kind \<Rightarrow> bool"
  assumes "unintended femaleKind"
    "\<forall> k. unintended k \<longrightarrow> errorOfSpecies k"
    "\<forall> k. errorOfSpecies k \<longrightarrow> excluded k"
  shows "excluded femaleKind"
  using assms by auto

lemma augustines_affirmation_of_both_sexes_excludes_an_exclusively_male_resurrection:
  fixes woman :: "'person"
    and rises female male :: "'person \<Rightarrow> bool"
  assumes "rises woman \<and> female woman"
    "\<forall> x. female x \<longrightarrow> \<not> male x"
  shows "\<not> (\<forall> x. rises x \<longrightarrow> male x)"
  using assms by auto

lemma the_creation_of_woman_supplies_a_particular_instance_for_the_restoration_principle:
  fixes femaleKind :: "'kind"
    and made belongs restored :: "'kind \<Rightarrow> bool"
  assumes "made femaleKind \<and> belongs femaleKind"
    "\<forall> k. made k \<longrightarrow> belongs k \<longrightarrow> restored k"
  shows "\<exists> k. restored k \<and> k = femaleKind"
  using assms by auto

lemma the_individuality_argument_for_stature_also_preserves_sex_difference_under_the_stated_restoration_rule:
  fixes first second :: "'person"
    and sexBefore sexAfter :: "'person \<Rightarrow> 'kind"
    and inflamed ashamed :: "'person \<Rightarrow> bool"
  assumes "sexBefore first \<noteq> sexBefore second"
    "\<forall> x. sexAfter x = sexBefore x"
    "\<forall> x. \<not> inflamed x"
    "\<forall> x. ashamed x \<longrightarrow> inflamed x"
  shows "\<not> (\<forall> x. sexAfter x = sexAfter first) \<and> (\<forall> x. \<not> ashamed x)"
  proof -
    have diverse: "\<not> (\<forall>x. sexAfter x = sexAfter first)" using preserving_each_individuals_own_attribute_precludes_uniformity_when_two_original_values_differ[where first=first and second=second and due=sexBefore and stature=sexAfter] assms(1,2) by blast
    with assms(3,4) show ?thesis by blast
  qed

lemma spiritual_maturity_of_a_woman_is_a_counterexample_to_restricting_paul_to_the_male_sex:
  fixes woman :: "'person"
    and strength male paulApplies :: "'person \<Rightarrow> bool"
  assumes "strength woman \<and> \<not> male woman"
    "\<forall> x. strength x \<longrightarrow> paulApplies x"
  shows "\<not> (\<forall> x. paulApplies x \<longrightarrow> male x)"
  using assms by auto

lemma strength_measured_by_merit_can_be_equal_across_different_sexes:
  fixes a b :: "'person"
    and sexOf :: "'person \<Rightarrow> 'kind"
    and merit strength :: "'person \<Rightarrow> nat"
    and measure :: "nat \<Rightarrow> nat"
  assumes "sexOf a \<noteq> sexOf b"
    "merit a = merit b"
    "\<forall> x. strength x = measure (merit x)"
  shows "sexOf a \<noteq> sexOf b \<and> strength a = strength b"
  using assms by auto

lemma what_the_species_requires_need_not_be_the_end_assigned_to_an_individual_formative_cause:
  fixes femaleKind :: "'kind"
    and localEnd requiredForSpecies universalEnd :: "'kind \<Rightarrow> bool"
  assumes "\<not> localEnd femaleKind"
    "requiredForSpecies femaleKind"
    "\<forall> k. requiredForSpecies k \<longrightarrow> universalEnd k"
  shows "universalEnd femaleKind \<and> \<not> (\<forall> k. universalEnd k \<longrightarrow> localEnd k)"
  using assms by auto

lemma a_single_postresurrection_meal_would_generalize_only_under_a_uniform_conformity_rule:
  fixes christ :: "'person"
    and eats begets :: "'person \<Rightarrow> bool"
  assumes "eats christ"
    "eats christ \<longrightarrow> (\<forall> x. eats x)"
    "\<forall> x. eats x \<longrightarrow> begets x"
  shows "\<forall> x. eats x \<and> begets x"
  using assms by auto

lemma inferring_every_restored_organs_familiar_operation_requires_a_universal_exercise_principle:
  fixes organ stomach :: "'kind"
    and restored engaged :: "'kind \<Rightarrow> bool"
  assumes "restored organ \<and> restored stomach"
    "\<forall> k. restored k \<longrightarrow> engaged k"
  shows "engaged organ \<and> engaged stomach"
  using assms by auto

lemma the_perfection_of_a_whole_implies_activity_of_every_member_only_under_a_distributive_rule:
  fixes person :: "'person"
    and belongs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and active :: "'kind \<Rightarrow> bool"
    and blessed :: "'person \<Rightarrow> bool"
  assumes "blessed person"
    "\<forall> k p. belongs k p \<longrightarrow> blessed p \<longrightarrow> active k"
  shows "\<forall> k. belongs k person \<longrightarrow> active k"
  using assms by auto

lemma including_all_pleasure_in_perfect_joy_requires_each_distinct_kind_of_pleasure_to_be_realised:
  fixes eating generation :: "'kind"
    and pleasant included practised :: "'kind \<Rightarrow> bool"
  assumes "pleasant eating \<and> pleasant generation"
    "\<forall> k. pleasant k \<longrightarrow> included k"
    "\<forall> k. included k \<longrightarrow> practised k"
  shows "practised eating \<and> practised generation"
  using assms by auto

lemma matthews_denial_of_marriage_removes_the_marital_setting_of_generation:
  fixes marries maritalGeneration :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. \<not> marries x"
    "\<forall> x. maritalGeneration x \<longrightarrow> marries x"
  shows "\<forall> x. \<not> maritalGeneration x"
  using assms by auto

lemma completed_population_and_quantity_with_no_subsequent_loss_remove_the_four_maintenance_ends:
  fixes death populationShort loss growthShort mustGenerate mustFeed :: "bool"
  assumes "\<not> death \<and> \<not> populationShort \<and> \<not> loss \<and> \<not> growthShort"
    "mustGenerate \<longrightarrow> death \<or> populationShort"
    "mustFeed \<longrightarrow> loss \<or> growthShort"
  shows "\<not> mustGenerate \<and> \<not> mustFeed"
  using assms by auto

lemma an_operation_solely_ordered_to_acquiring_or_maintaining_bodily_integrity_is_outside_the_articles_final_mode_of_life:
  fixes feeding sleep generation :: "'kind"
    and firstOnly reachesLast ordinary :: "'kind \<Rightarrow> bool"
  assumes "firstOnly feeding \<and> firstOnly sleep \<and> firstOnly generation"
    "\<forall> k. firstOnly k \<longrightarrow> \<not> reachesLast k"
    "\<forall> k. ordinary k \<longrightarrow> reachesLast k"
  shows "\<not> ordinary feeding \<and> \<not> ordinary sleep \<and> \<not> ordinary generation"
  using assms by blast

lemma a_meal_performed_to_show_identity_can_establish_eating_without_a_need_for_food:
  fixes christ :: "'person"
    and eats needsFood demonstrates :: "'person \<Rightarrow> bool"
  assumes "demonstrates christ \<and> \<not> needsFood christ"
    "\<forall> x. demonstrates x \<longrightarrow> eats x"
  shows "(\<exists> x. eats x \<and> \<not> needsFood x) \<and> \<not> (\<forall> x. eats x \<longrightarrow> needsFood x)"
  using assms by auto

lemma a_member_can_serve_individual_integrity_even_in_the_absence_of_its_familiar_act:
  fixes member :: "'kind"
    and manifests acts belongs :: "'kind \<Rightarrow> bool"
  assumes "manifests member \<and> \<not> acts member"
    "\<forall> k. manifests k \<longrightarrow> belongs k"
  shows "(\<exists> k. belongs k \<and> \<not> acts k) \<and> \<not> (\<forall> k. manifests k \<longrightarrow> acts k)"
  proof -
    have ex: "\<exists>k. belongs k \<and> \<not> acts k" using assms by blast
    have distinctive: "\<not> (\<forall>k. manifests k \<longrightarrow> acts k)" using manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent[where member=member and manifests=manifests and operates=acts] assms(1) by blast
    from ex distinctive show ?thesis by blast
  qed

lemma participation_through_reason_does_not_require_every_nutritive_operation_to_constitute_beatitude:
  fixes eating rationalAct :: "'kind"
    and specific constitutive :: "'kind \<Rightarrow> bool"
  assumes "\<not> specific eating \<and> constitutive rationalAct"
    "\<forall> k. constitutive k \<longrightarrow> specific k"
  shows "specific rationalAct \<and> \<not> constitutive eating"
  using assms by auto

lemma a_medicinal_pleasure_can_be_pleasant_without_being_required_for_the_final_good:
  fixes remedy :: "'kind"
    and pleasant soughtInItself required :: "'kind \<Rightarrow> bool"
  assumes "pleasant remedy \<and> \<not> soughtInItself remedy"
    "\<forall> k. required k \<longrightarrow> soughtInItself k"
  shows "pleasant remedy \<and> \<not> required remedy"
  using assms by auto

end
