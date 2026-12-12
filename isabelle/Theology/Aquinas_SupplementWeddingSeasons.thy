theory Aquinas_SupplementWeddingSeasons
  imports Aquinas_SupplementDispensationAndPrecepts
begin

lemma the_permission_to_celebrate_other_sacraments_at_a_time_reaches_weddings_only_if_all_sacraments_share_the_same_celebratory_circumstances:
  fixes wedding other :: "'e"
    and sacrament allowedAtTime :: "'e \<Rightarrow> bool"
  assumes "sacrament other \<and> allowedAtTime other"
      "sacrament wedding"
      "(\<forall> x y. sacrament x \<longrightarrow> sacrament y \<longrightarrow> allowedAtTime x \<longrightarrow> allowedAtTime y)"
  shows "allowedAtTime wedding"
  using assms by blast

lemma the_objection_from_a_marital_request_requires_an_ordering_of_the_two_cases_by_the_kind_of_distraction_relevant_to_the_rule:
  fixes wedding request :: "'e"
    and degreeOfDistraction :: "'e \<Rightarrow> nat"
    and permitted :: "'e \<Rightarrow> bool"
  assumes "degreeOfDistraction wedding \<le> degreeOfDistraction request"
      "permitted request"
      "(\<forall> x y. degreeOfDistraction x \<le> degreeOfDistraction y \<longrightarrow> permitted y \<longrightarrow> permitted x)"
  shows "permitted wedding"
  using assms by blast

lemma continued_validity_excludes_a_time_restriction_only_if_every_infringement_of_a_statute_is_diriment:
  fixes union :: "'e"
    and violatesStatute invalid :: "'e \<Rightarrow> bool"
  assumes "\<not> invalid union"
      "(\<forall> x. violatesStatute x \<longrightarrow> invalid x)"
  shows "\<not> violatesStatute union"
  using assms by blast

lemma a_time_for_embracing_and_a_time_for_abstention_exclude_a_uniform_rule_for_every_time_on_the_contrarys_reading:
  fixes first second :: "'t"
    and fittingTime :: "'t \<Rightarrow> bool"
  assumes "fittingTime first"
      "\<not> fittingTime second"
  shows "((\<exists> t. fittingTime t)) \<and> \<not> ((\<forall> t. fittingTime t))"
  using assms by blast

datatype calendar_for_weddings = AdventToEpiphany | SeptuagesimaToEasterOctave |
 BeforeAscensionToPentecostOctave | OutsideThosePeriods
fun seasonal_obstacle_to_celebration :: "calendar_for_weddings \<Rightarrow> bool" where
 "seasonal_obstacle_to_celebration OutsideThosePeriods = False" |
 "seasonal_obstacle_to_celebration _ = True"
lemma the_three_named_liturgical_periods_and_only_these_form_the_stated_seasonal_obstacle:
 "seasonal_obstacle_to_celebration season \<longleftrightarrow> season \<noteq> OutsideThosePeriods"
 by (cases season) auto

lemma a_distinctive_feature_of_celebrating_a_wedding_blocks_the_inference_from_other_sacramental_celebrations:
  fixes nuptials other :: "'e"
    and customaryPublicRejoicing :: "'e \<Rightarrow> bool"
  assumes "customaryPublicRejoicing nuptials"
      "\<not> customaryPublicRejoicing other"
  shows "nuptials \<noteq> other"
  using assms by auto

lemma the_reply_reverses_the_objections_estimate_of_relative_distraction:
  fixes nuptials privateRequest :: "'e"
    and distraction :: "'e \<Rightarrow> nat"
  assumes "distraction privateRequest < distraction nuptials"
  shows "\<not> distraction nuptials \<le> distraction privateRequest"
  using assms by arith

lemma a_temporary_penitential_separation_is_compatible_with_sacramental_validity_when_time_is_not_an_essential_condition:
  fixes marriage :: "'e"
    and atForbiddenTime temporarySeparation essentialsPresent valid :: "'e \<Rightarrow> bool"
  assumes "atForbiddenTime marriage"
      "(\<forall> x. atForbiddenTime x \<longrightarrow> temporarySeparation x)"
      "essentialsPresent marriage"
      "(\<forall> x. essentialsPresent x \<longrightarrow> valid x)"
  shows "temporarySeparation marriage \<and> valid marriage"
  using assms by blast

end
