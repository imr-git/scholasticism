theory Substantial_Bearers_And_Dimensive_Quantity
  imports Seeing_The_Gift_And_Judging_Extraordinary_Appearances
begin

lemma a_customary_sensible_sign_makes_the_sacrament_deceptive_only_if_its_substantial_inference_is_unrestricted:
  fixes sign :: "'s"
    and perceptible ordinaryBearer veridical :: "'s \<Rightarrow> bool"
  assumes "perceptible sign"
    "\<not> ordinaryBearer sign"
    "\<forall> s. perceptible s \<longrightarrow> veridical s \<longrightarrow> ordinaryBearer s"
  shows "\<not> veridical sign"
  using assms by blast

lemma a_common_law_and_a_privileged_case_can_belong_to_one_order_if_the_common_law_has_a_restricted_scope:
  fixes rite :: "'c"
    and ordinary special ordered :: "'c \<Rightarrow> bool"
  assumes "special rite"
    "\<not> ordinary rite"
    "\<forall> c. ordinary c \<or> special c \<longrightarrow> ordered c"
  shows "ordered rite \<and> \<not> (\<forall> c. ordered c \<longrightarrow> ordinary c)"
  using assms by blast

lemma removing_actual_inherence_would_remove_the_definition_of_an_accident_if_actual_inherence_were_part_of_that_definition:
  fixes quality :: "'e"
    and accident inheres :: "'e \<Rightarrow> bool"
  assumes "accident quality"
    "\<forall> x. accident x \<longrightarrow> inheres x"
  shows "\<not> (accident quality \<and> \<not> inheres quality)"
  using assms by blast

lemma preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance:
  fixes quality :: "'e"
    and aptToInhere actuallyInheres selfSubsistingByNature isSubstance :: "'e \<Rightarrow> bool"
  assumes "aptToInhere quality"
    "\<not> actuallyInheres quality"
    "\<forall> x. aptToInhere x \<longrightarrow> \<not> selfSubsistingByNature x"
    "\<forall> x. isSubstance x \<longrightarrow> selfSubsistingByNature x"
  shows "(aptToInhere quality \<and> \<not> actuallyInheres quality) \<and> \<not> isSubstance quality"
  using assms by blast

lemma loss_of_the_subject_would_make_a_quality_unavailable_to_sense_if_no_acquired_individuation_could_persist:
  fixes quality :: "'e"
    and hasSubject individual sensible :: "'e \<Rightarrow> bool"
  assumes "\<not> hasSubject quality"
    "\<forall> x. individual x \<longrightarrow> hasSubject x"
    "\<forall> x. sensible x \<longrightarrow> individual x"
  shows "\<not> sensible quality"
  using assms by blast

lemma the_numerical_identity_acquired_before_conversion_can_persist_and_ground_particular_sensible_access_after_it:
  fixes before after :: "'t"
    and identity :: "'t \<Rightarrow> 'i"
    and individual :: "'i \<Rightarrow> bool"
    and inheres sensible :: "'t \<Rightarrow> bool"
  assumes "individual (identity before)"
    "identity before = identity after"
    "\<not> inheres after"
    "\<forall> t. individual (identity t) \<longrightarrow> sensible t"
  shows "(individual (identity after) \<and> sensible after) \<and> \<not> (\<forall> t. individual (identity t) \<longrightarrow> inheres t)"
  using assms by metis

lemma the_objection_from_angelic_simplicity_combines_an_invariance_of_composition_with_the_rank_assigned_to_sensible_beings:
  fixes materialBefore existentialBefore materialAfter existentialAfter simplerThanAngels :: "bool"
  assumes "\<not> materialBefore \<and> \<not> existentialBefore"
    "(materialAfter \<longrightarrow> materialBefore) \<and> (existentialAfter \<longrightarrow> existentialBefore)"
    "\<not> materialAfter \<longrightarrow> \<not> existentialAfter \<longrightarrow> simplerThanAngels"
  shows "simplerThanAngels"
  using assms by blast

lemma a_change_in_who_has_being_allows_existential_composition_alongside_the_existing_quantitative_parts:
  fixes species :: "'e"
    and hasBeing distinctFromBeing hasParts absolutelySimple :: "'e \<Rightarrow> bool"
  assumes "hasBeing species"
    "\<forall> x. hasBeing x \<longrightarrow> distinctFromBeing x"
    "hasParts species"
    "\<forall> x. absolutelySimple x \<longrightarrow> \<not> hasParts x"
  shows "(distinctFromBeing species \<and> hasParts species) \<and> \<not> absolutelySimple species"
  using assms by blast

lemma the_name_of_the_former_substance_can_remain_with_the_species_even_after_the_substance_has_ceased:
  fixes before after :: "'t"
    and nameOfSign :: "'t \<Rightarrow> 'n"
    and breadName :: "'n"
    and breadPresent :: "'t \<Rightarrow> bool"
  assumes "nameOfSign before = breadName"
    "nameOfSign after = nameOfSign before"
    "\<not> breadPresent after"
  shows "nameOfSign after = breadName \<and> \<not> (\<forall> t. nameOfSign t = breadName \<longrightarrow> breadPresent t)"
  using assms by metis

lemma excluding_surrounding_air_as_a_bearer_and_christ_as_the_subject_leaves_no_substantial_bearer_for_the_remaining_accidents:
  fixes body air :: "'s"
    and atAltar bears sharesPosition :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. bears s \<longrightarrow> atAltar s \<or> s = air"
    "\<forall> s. atAltar s \<longrightarrow> s = body"
    "\<not> bears body"
    "\<forall> s. bears s \<longrightarrow> sharesPosition s"
    "\<not> sharesPosition air"
  shows "\<not> (\<exists> s. bears s)"
proof -
  have available: "\<forall>s. bears s \<longrightarrow> atAltar s" using assms(1,4,5) by metis
  show ?thesis by (rule the_remaining_accidents_have_no_substantial_subject_among_the_substances_at_the_altar[OF available assms(2,3)])
qed

lemma a_material_subject_requirement_for_every_kind_of_bearing_would_exclude_a_dimensional_accident_as_bearer_of_color:
  fixes quantity color :: "'e"
    and material :: "'e \<Rightarrow> bool"
    and bears :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> material quantity"
    "\<forall> x y. bears x y \<longrightarrow> material x"
  shows "\<not> bears quantity color"
  using assms by blast

lemma receiving_color_through_a_surface_allows_the_surface_to_be_an_intermediate_subject:
  fixes surface color :: "'e"
    and sustained :: "'e \<Rightarrow> bool"
    and receivedThrough bears :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "receivedThrough color surface"
    "sustained surface"
    "\<forall> q c. sustained q \<longrightarrow> receivedThrough c q \<longrightarrow> bears q c"
  shows "\<exists> q. sustained q \<and> bears q color"
  using assms by blast

lemma a_shared_ultimate_source_of_individuality_would_exclude_mediation_only_under_an_exclusive_source_rule:
  fixes quality dimensions bread :: "'e"
    and fromSource :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fromSource quality bread"
    "bread \<noteq> dimensions"
    "\<forall> x y z. fromSource x y \<longrightarrow> fromSource x z \<longrightarrow> y = z"
  shows "\<not> fromSource quality dimensions"
  using assms by blast

lemma a_quantitative_difference_of_position_can_individuate_two_instances_of_one_visible_quality:
  fixes first second :: "'q"
    and kind :: "'q \<Rightarrow> 'k"
    and position :: "'q \<Rightarrow> 'p"
  assumes "kind first = kind second"
    "position first \<noteq> position second"
  shows "first \<noteq> second \<and> kind first = kind second"
  using assms by metis

lemma the_aristotelian_measure_of_density_would_require_remaining_matter_if_every_dense_quality_still_required_its_original_cause:
  fixes sign :: "'e"
    and dense matterPresent :: "'e \<Rightarrow> bool"
  assumes "\<not> matterPresent sign"
    "\<forall> x. dense x \<longrightarrow> matterPresent x"
  shows "\<not> dense sign"
  using assms by blast

lemma a_density_quality_normally_following_matter_can_persist_on_the_first_cause_principle_already_used_for_the_accidents:
  fixes after :: "'t"
    and sustained matterPresent densityQuality :: "'t \<Rightarrow> bool"
  assumes "sustained after"
    "\<not> matterPresent after"
    "\<forall> t. sustained t \<longrightarrow> densityQuality t"
  shows "(densityQuality after \<and> \<not> matterPresent after) \<and> \<not> (\<forall> t. densityQuality t \<longrightarrow> matterPresent t)"
  by (rule the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes[where stage=after and primarySupport=sustained and secondaryPresent=matterPresent and effect=densityQuality, OF assms(1-3)])

lemma reducing_every_quantity_without_material_subject_to_mathematical_abstraction_would_exclude_sensible_qualities:
  fixes dimension :: "'e"
    and separated mathematical sensibleBearer :: "'e \<Rightarrow> bool"
  assumes "separated dimension"
    "\<forall> x. separated x \<longrightarrow> mathematical x"
    "\<forall> x. mathematical x \<longrightarrow> \<not> sensibleBearer x"
  shows "\<not> sensibleBearer dimension"
  using assms by blast

lemma abstracting_from_sensible_matter_differs_from_losing_a_substantial_subject_while_remaining_sensibly_colored:
  fixes dimension :: "'e"
    and subjectless colored mathematicalAbstraction :: "'e \<Rightarrow> bool"
  assumes "subjectless dimension"
    "colored dimension"
    "\<forall> x. mathematicalAbstraction x \<longrightarrow> \<not> colored x"
  shows "subjectless dimension \<and> \<not> mathematicalAbstraction dimension \<and> \<not> (\<forall> x. subjectless x \<longrightarrow> mathematicalAbstraction x)"
  using assms by blast

lemma the_factor_that_divides_a_quality_can_identify_its_immediate_quantitative_subject_under_the_counterarguments_criterion:
  fixes color dimensions :: "'e"
    and dividesWith immediateSubject :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dividesWith color dimensions"
    "\<forall> x y. dividesWith x y \<longrightarrow> immediateSubject y x"
  shows "\<exists> y. immediateSubject y color"
  using assms by blast

lemma two_lines_can_agree_in_specific_form_and_differ_in_position_so_specific_form_does_not_determine_their_dimensional_individuality:
  fixes first second :: "'l"
    and form :: "'l \<Rightarrow> 'f"
    and place :: "'l \<Rightarrow> 'p"
  assumes "form first = form second"
    "place first \<noteq> place second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. form x = form y \<longrightarrow> x = y)"
  using assms by metis

end
