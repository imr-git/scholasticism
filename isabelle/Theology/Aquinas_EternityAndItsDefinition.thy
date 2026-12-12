theory Aquinas_EternityAndItsDefinition
  imports Aquinas_PersistenceAcquisitionAndChange
begin

lemma the_negative_definition_would_imply_defect_if_every_negative_term_denoted_a_missing_due_good:
  fixes unbounded defect perfect :: "bool"
  assumes "unbounded \<longrightarrow> defect"
    "perfect"
    "perfect \<longrightarrow> \<not> defect"
  shows "\<not> unbounded"
  using assms by auto

lemma defining_duration_generically_by_a_living_subject_requires_a_restriction_of_its_scope:
  fixes stone :: "'kind"
    and endures lives :: "'kind \<Rightarrow> bool"
  assumes "endures stone \<and> \<not> lives stone"
  shows "\<not> (\<forall> k. endures k \<longrightarrow> lives k)"
  using assms by auto

lemma a_simple_eternity_cannot_be_a_whole_in_the_exclusively_partitive_sense:
  fixes whole simple parts :: "bool"
  assumes "whole \<longrightarrow> parts"
    "simple"
    "simple \<longrightarrow> \<not> parts"
  shows "\<not> whole"
  using assms by auto

lemma distinct_scriptural_days_would_exclude_simultaneous_possession_on_a_literal_temporal_reading:
  fixes early late :: "'kind"
    and day :: "'kind \<Rightarrow> bool"
    and together :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "day early \<and> day late \<and> early \<noteq> late"
    "\<forall> x y. day x \<longrightarrow> day y \<longrightarrow> x \<noteq> y \<longrightarrow> \<not> together x y"
  shows "\<not> (\<forall> x y. day x \<longrightarrow> day y \<longrightarrow> together x y)"
  using assms by auto

lemma the_adjective_perfect_is_redundant_if_it_has_exactly_the_same_extension_as_whole:
  fixes whole perfect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. whole k \<longleftrightarrow> perfect k"
  shows "\<forall> k. (whole k \<and> perfect k) \<longleftrightarrow> whole k"
  using assms by auto

lemma the_objection_excludes_possession_only_by_reading_it_as_a_predicate_disjoint_from_duration:
  fixes eternity :: "'kind"
    and duration possession :: "'kind \<Rightarrow> bool"
  assumes "duration eternity"
    "\<forall> k. possession k \<longrightarrow> \<not> duration k"
  shows "\<not> possession eternity"
  using assms by auto

lemma the_numbering_of_before_and_after_requires_distinct_phases_of_motion:
  fixes prior later :: "'kind"
    and occurs :: "'kind \<Rightarrow> bool"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "occurs prior \<and> occurs later \<and> before prior later"
    "\<forall> k. \<not> before k k"
  shows "prior \<noteq> later \<and> (\<exists> x y. occurs x \<and> occurs y \<and> before x y)"
  using assms by auto

lemma a_negative_characterization_can_identify_a_simple_subject_without_predicating_a_defect:
  fixes point :: "'kind"
    and hasPart deficient :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasPart point"
    "\<not> deficient point"
  shows "\<not> (\<forall> k. \<not> hasPart k \<longrightarrow> deficient k)"
  using assms by auto

lemma life_licenses_an_inference_to_operation_that_a_bare_attribution_of_being_does_not:
  fixes agent stone :: "'kind"
    and existsHere lives operates :: "'kind \<Rightarrow> bool"
  assumes "lives agent"
    "\<forall> k. lives k \<longrightarrow> operates k"
    "existsHere stone \<and> \<not> operates stone"
  shows "operates agent \<and> \<not> (\<forall> k. existsHere k \<longrightarrow> operates k)"
  using assms by auto

lemma wholeness_as_lacking_nothing_does_not_commit_the_definition_to_composition:
  fixes life :: "'kind"
    and complete hasParts :: "'kind \<Rightarrow> bool"
  assumes "complete life"
    "\<not> hasParts life"
  shows "\<not> (\<forall> k. complete k \<longrightarrow> hasParts k)"
  using assms by auto

lemma temporal_terms_can_be_predicated_metaphorically_without_implying_succession_in_the_subject:
  fixes saying :: "'kind"
    and predicated literal :: "'kind \<Rightarrow> bool"
  assumes "predicated saying"
    "\<not> literal saying"
  shows "\<not> (\<forall> k. predicated k \<longrightarrow> literal k)"
  using assms by auto

lemma simultaneity_and_perfection_rule_out_time_and_its_instant_for_different_reasons:
  fixes time instant :: "'kind"
    and simultaneous complete :: "'kind \<Rightarrow> bool"
  assumes "\<not> simultaneous time"
    "simultaneous instant \<and> \<not> complete instant"
  shows "\<not> (simultaneous time \<and> complete time) \<and> \<not> (simultaneous instant \<and> complete instant) \<and> \<not> (\<forall> k. simultaneous k \<longrightarrow> complete k)"
  using assms by auto

lemma possession_names_a_stability_that_excludes_lapse_in_the_life_possessed:
  fixes held lost :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. held k"
    "\<forall> k. held k \<longrightarrow> \<not> lost k"
  shows "\<not> (\<exists> k. lost k)"
  using assms by auto

lemma taking_the_stationary_now_to_make_eternity_as_an_effect_makes_a_created_predicate_of_it:
  fixes god eternity :: "'kind"
    and made :: "'kind \<Rightarrow> bool"
  assumes "made eternity"
    "\<not> made god"
  shows "god \<noteq> eternity"
  using assms by auto

lemma being_before_or_beyond_what_measures_one_would_violate_the_objectors_limit_on_measurement:
  fixes beforeMeasure afterMeasure measured :: "bool"
  assumes "beforeMeasure \<and> afterMeasure"
    "measured \<longrightarrow> \<not> beforeMeasure \<and> \<not> afterMeasure"
  shows "\<not> measured"
  using assms by auto

lemma an_external_measure_of_eternity_would_require_god_to_be_measured_by_something_other:
  fixes god :: "'kind"
    and measures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and eternal :: "bool"
  assumes "eternal \<longrightarrow> (\<exists> m. m \<noteq> god \<and> measures m god)"
    "\<forall> m. m \<noteq> god \<longrightarrow> \<not> measures m god"
  shows "\<not> eternal"
  using assms by auto

lemma tense_in_scripture_would_imply_divine_succession_if_verbal_tense_located_a_change_in_the_subject:
  fixes tensed divineSuccession eternal :: "bool"
  assumes "tensed"
    "tensed \<longrightarrow> divineSuccession"
    "eternal \<longrightarrow> \<not> divineSuccession"
  shows "\<not> eternal"
  using assms by auto

lemma the_creedal_threefold_predication_assigns_eternity_to_each_named_person:
  fixes father son spirit :: "'person"
    and eternal :: "'person \<Rightarrow> bool"
  assumes "eternal father \<and> eternal son \<and> eternal spirit"
  shows "\<forall> p. (p = father \<or> p = son \<or> p = spirit) \<longrightarrow> eternal p"
  using assms by auto

lemma identity_with_the_uniform_act_of_being_supplies_the_step_beyond_ordinary_eternal_predication:
  fixes god :: "'kind"
    and being duration :: "'kind \<Rightarrow> 'kind"
    and fixed eternal :: "'kind \<Rightarrow> bool"
  assumes "fixed god"
    "\<forall> k. fixed k \<longrightarrow> eternal k"
    "god = being god"
    "\<forall> k. fixed k \<longrightarrow> being k = duration k"
  shows "eternal god \<and> duration god = god"
  using divine_duration_is_its_own_eternity[where god=god and being=being and duration=duration and fixed=fixed and eternal=eternal, OF assms] by simp

lemma making_an_apprehension_and_communicating_a_participation_do_not_make_the_divine_reality:
  fixes concept participation god :: "'kind"
    and made :: "'kind \<Rightarrow> bool"
  assumes "made concept"
    "made participation"
    "\<not> made god"
  shows "concept \<noteq> god \<and> participation \<noteq> god"
  using assms by auto

lemma every_assigned_age_can_be_exceeded_without_postulating_a_time_after_divine_eternity:
  shows "(\<forall> n::nat. \<exists> k::nat. n < k) \<and> \<not> (\<exists> k::nat. \<forall> n::nat. n \<le> k)"
  using a_sufficiently_long_finite_segment_for_each_construction_does_not_give_one_segment_for_every_construction .

lemma identity_of_measure_and_measured_excludes_a_distinct_external_standard:
  fixes god eternity :: "'kind"
    and standard :: "'kind \<Rightarrow> bool"
  assumes "eternity = god"
    "\<forall> k. standard k \<longrightarrow> k = eternity"
  shows "\<not> (\<exists> k. standard k \<and> k \<noteq> god)"
  using assms by auto

lemma distinct_tenses_can_refer_to_different_times_included_in_one_unchanged_eternity:
  fixes past future :: "'kind"
    and included :: "'kind \<Rightarrow> bool"
    and divineState :: "'kind \<Rightarrow> nat"
  assumes "included past \<and> included future"
    "past \<noteq> future"
    "divineState past = divineState future"
  shows "\<exists> x y. x \<noteq> y \<and> included x \<and> included y \<and> divineState x = divineState y"
  using assms by auto

lemma the_sons_credal_eternity_excludes_identifying_eternity_with_being_unbegotten:
  fixes father son :: "'person"
    and eternal born unbegotten :: "'person \<Rightarrow> bool"
  assumes "unbegotten father"
    "eternal son"
    "born son"
    "\<forall> p. unbegotten p \<longrightarrow> \<not> born p"
  shows "unbegotten father \<and> \<not> (\<forall> p. eternal p \<longrightarrow> unbegotten p)"
  using the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin[where father=father and son=son and everlasting=eternal and born=born and unbegotten=unbegotten, OF assms] .

end
