theory Aquinas_SupplementDifferencesOfCondition
  imports Aquinas_SupplementPresenceAndRest
begin

lemma delivering_some_within_a_region_while_others_remain_distinguishes_partial_release_from_deliverance_of_the_whole:
  fixes father other :: "'e"
    and inRegion released :: "'e \<Rightarrow> bool"
  assumes "inRegion father \<and> released father"
      "inRegion other \<and> \<not> released other"
  shows "((\<exists> x. inRegion x \<and> released x)) \<and> \<not> ((\<forall> x. inRegion x \<longrightarrow> released x))"
  using assms by blast

lemma naming_the_place_of_descent_in_the_creed_can_support_a_common_regional_term_without_identifying_every_occupants_condition:
  fixes fathers :: "'e"
    and calledInferi siteOfFathers :: "'e \<Rightarrow> bool"
  assumes "calledInferi fathers \<and> siteOfFathers fathers"
  shows "(\<exists> r. calledInferi r \<and> siteOfFathers r)"
  using assms by blast

lemma the_identification_of_jobs_destination_with_the_deepest_place_requires_an_unqualified_reading_of_his_words:
  fixes job :: "'e"
    and goesToFathers goesToDeepest :: "'e \<Rightarrow> bool"
  assumes "goesToFathers job"
      "goesToDeepest job"
  shows "(\<exists> s. goesToFathers s \<and> goesToDeepest s)"
  using assms by blast

lemma a_condition_from_which_release_occurs_differs_from_one_that_excludes_every_release:
  fixes fathers condemned :: "'e"
    and admitsRelease :: "'e \<Rightarrow> bool"
  assumes "admitsRelease fathers"
      "\<not> admitsRelease condemned"
  shows "fathers \<noteq> condemned"
  using assms by auto

lemma the_rest_ascribed_to_lazarus_is_a_counterexample_to_a_universal_denial_of_rest_in_the_fathers_condition:
  fixes lazarus :: "'e"
    and amongFathers rests :: "'e \<Rightarrow> bool"
  assumes "amongFathers lazarus \<and> rests lazarus"
  shows "\<not> ((\<forall> x. amongFathers x \<longrightarrow> \<not> rests x))"
  using assms by blast

lemma sensible_penalty_and_permanence_distinguish_two_conditions_even_if_one_places_their_sites_in_a_common_region:
  fixes fathers condemned region :: "'e"
    and locatedIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sensiblePenalty permanent :: "'e \<Rightarrow> bool"
  assumes "locatedIn fathers region \<and> locatedIn condemned region"
      "(\<not> sensiblePenalty fathers \<and> \<not> permanent fathers) \<and> (sensiblePenalty condemned \<and> permanent condemned)"
  shows "locatedIn fathers region \<and> locatedIn condemned region \<and> fathers \<noteq> condemned"
  using assms by auto

lemma a_regional_name_for_the_creedal_descent_can_apply_to_the_part_freed_without_asserting_the_release_of_all:
  fixes freed remnant region :: "'e"
    and within :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and delivered :: "'e \<Rightarrow> bool"
  assumes "within freed region \<and> delivered freed"
      "within remnant region \<and> \<not> delivered remnant"
  shows "((\<exists> x. within x region \<and> delivered x)) \<and> ((\<exists> x. within x region \<and> \<not> delivered x))"
  using assms by blast

lemma being_deeper_than_an_exterior_site_is_compatible_with_not_being_the_deepest_among_penal_sites:
  fixes exterior fathers lower :: "nat"
  assumes "exterior < fathers"
      "fathers < lower"
  shows "exterior < fathers \<and> \<not> lower \<le> fathers"
  using assms by arith

lemma the_same_general_name_for_an_impediment_fixes_the_destination_only_if_every_relevant_aspect_is_shared:
  fixes fathers children :: "'e"
    and impedimentName condition :: "'e \<Rightarrow> nat"
  assumes "impedimentName fathers = impedimentName children"
      "condition fathers \<noteq> condition children"
  shows "\<not> ((\<forall> x y. impedimentName x = impedimentName y \<longrightarrow> condition x = condition y))"
  using assms by blast

lemma a_minimum_relative_to_one_class_of_penalties_does_not_bound_all_penalties_outside_that_class:
  fixes personalMinimum fathersDelay :: "nat"
  assumes "fathersDelay < personalMinimum"
  shows "\<not> personalMinimum \<le> fathersDelay"
  using assms by arith

lemma the_temporal_and_final_cases_are_distinguished_by_duration_in_both_halves_of_the_contrarys_analogy:
  fixes purgatory hell fathers children :: "'e"
    and temporary :: "'e \<Rightarrow> bool"
  assumes "temporary purgatory \<and> \<not> temporary hell"
      "temporary fathers \<and> \<not> temporary children"
  shows "purgatory \<noteq> hell \<and> fathers \<noteq> children"
  using assms by auto

lemma hope_for_final_vision_distinguishes_the_fathers_condition_even_under_a_shared_geographical_hypothesis:
  fixes fathers children region :: "'e"
    and hopesForVision illuminatedByGrace :: "'e \<Rightarrow> bool"
    and associatedWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hopesForVision fathers \<and> illuminatedByGrace fathers"
      "\<not> hopesForVision children"
      "associatedWith fathers region \<and> associatedWith children region"
  shows "fathers \<noteq> children \<and> (associatedWith fathers region \<and> associatedWith children region)"
  using assms by auto

lemma an_impediment_ascribed_to_common_nature_can_remain_when_a_personal_impediment_has_been_removed:
  fixes fathers children :: "'e"
    and impededInNature impededPersonally :: "'e \<Rightarrow> bool"
  assumes "impededInNature fathers \<and> \<not> impededPersonally fathers"
      "impededInNature children \<and> impededPersonally children"
  shows "((\<exists> x. impededInNature x \<and> \<not> impededPersonally x)) \<and> ((\<exists> x. impededInNature x \<and> impededPersonally x))"
  using assms by blast

lemma a_delay_arising_from_nature_alone_falls_outside_the_class_used_to_state_augustines_minimum:
  fixes fathers :: "'e"
    and delayed personallyPenalized :: "'e \<Rightarrow> bool"
  assumes "delayed fathers \<and> \<not> personallyPenalized fathers"
  shows "\<not> ((\<forall> x. delayed x \<longrightarrow> personallyPenalized x))"
  using assms by blast

end
