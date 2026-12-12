theory Aquinas_SupplementFormAndReplacement
  imports Aquinas_SupplementIntegrityAndParts
begin

lemma assimilation_of_material_from_animal_food_does_not_make_its_previous_specific_form_persist_in_the_recipient:
  fixes earlier later :: "'e"
    and portion specificForm :: "'e \<Rightarrow> nat"
  assumes "portion earlier = portion later"
      "specificForm earlier \<noteq> specificForm later"
  shows "\<not> ((\<forall> x y. portion x = portion y \<longrightarrow> specificForm x = specificForm y))"
  using assms by blast

lemma material_assigned_exclusively_to_eve_cannot_also_be_assigned_to_adam_under_a_single_recipient_rule:
  fixes adam eve :: "'e"
    and recipient :: "'e"
  assumes "recipient = eve"
      "adam \<noteq> eve"
  shows "recipient \<noteq> adam"
  using assms by auto

lemma one_material_token_cannot_have_two_different_single_recipients_even_if_it_had_two_historical_subjects:
  fixes first second token :: "'e"
    and historical :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and recipient :: "'e \<Rightarrow> 'e"
  assumes "historical token first \<and> historical token second"
      "first \<noteq> second"
  shows "((\<exists> p. historical p first \<and> historical p second)) \<and> \<not> (recipient token = first \<and> recipient token = second)"
  using assms by auto

lemma a_shared_provenance_for_transmitted_material_can_conflict_with_two_exclusive_claims_even_across_generations:
  fixes child former :: "'e"
    and selected :: "'e \<Rightarrow> bool"
  assumes "child \<noteq> former"
      "selected child \<and> selected former"
      "(\<forall> x y. selected x \<longrightarrow> selected y \<longrightarrow> x = y)"
  shows "False"
  using assms by blast

lemma the_suggestion_that_only_surplus_passes_on_fails_in_the_objections_case_if_every_available_portion_was_constitutive:
  fixes token :: "'e"
    and available constitutive surplus :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. available p \<longrightarrow> constitutive p)"
      "(\<forall> p. constitutive p \<longrightarrow> \<not> surplus p)"
      "available token"
  shows "\<not> surplus token"
  using assms by blast

lemma whatever_the_article_counts_as_true_human_tissue_falls_under_its_stated_relation_to_the_rational_soul:
  fixes belongs informed eligible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. belongs x \<longrightarrow> informed x)"
      "(\<forall> x. informed x \<longrightarrow> eligible x)"
  shows "(\<forall> x. belongs x \<longrightarrow> eligible x)"
  using assms by blast

lemma if_omitting_a_constitutive_part_makes_the_body_incomplete_then_full_integrity_excludes_its_omission:
  fixes part :: "'e"
    and omitted :: "'e \<Rightarrow> bool"
    and complete :: "bool"
  assumes "complete"
      "omitted part \<longrightarrow> \<not> complete"
  shows "\<not> omitted part"
  using assms by blast

lemma the_turnover_of_every_officeholder_is_compatible_with_preservation_of_all_the_offices_in_the_city_analogy:
  fixes witness :: "'e"
    and oldOccupant :: "'e \<Rightarrow> nat"
    and successor :: "nat \<Rightarrow> nat"
  assumes "(\<forall> r s. oldOccupant r = oldOccupant s \<longrightarrow> r = s)"
      "(\<forall> a b. successor a = successor b \<longrightarrow> a = b)"
      "(\<forall> r. successor (oldOccupant r) \<noteq> oldOccupant r)"
  shows "((\<forall> r s. successor (oldOccupant r) = successor (oldOccupant s) \<longleftrightarrow> r = s)) \<and> ((\<exists> r. successor (oldOccupant r) \<noteq> oldOccupant r))"
  proof -
    have unique: "\<And>r s. successor (oldOccupant r) = successor (oldOccupant s) \<Longrightarrow> r = s" using assms(1,2) by metis
    have changed: "successor (oldOccupant witness) \<noteq> oldOccupant witness" using assms(3) by simp
    with unique show ?thesis by blast
  qed

lemma a_new_form_can_classify_the_same_matter_as_human_without_identifying_the_old_ox_form_with_the_new_one:
  fixes former present :: "'e"
    and samePortion :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and bovine human :: "'e \<Rightarrow> bool"
  assumes "samePortion former present"
      "bovine former \<and> human present \<and> \<not> bovine present"
  shows "((\<exists> x. samePortion x present \<and> bovine x)) \<and> (human present \<and> \<not> bovine present)"
  using assms by blast

lemma the_articles_assignment_of_the_rib_to_eve_follows_from_its_role_in_species_propagation_in_the_recipient:
  fixes rib adam eve :: "'e"
    and propagatesTo integralTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "propagatesTo rib eve \<and> \<not> integralTo rib adam"
      "(\<forall> p x. propagatesTo p x \<longrightarrow> integralTo p x)"
  shows "integralTo rib eve \<and> \<not> integralTo rib adam"
  using assms by blast

definition prior_bodily_claim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
 "prior_bodily_claim degreeA timeA degreeB timeB \<longleftrightarrow> degreeB < degreeA \<or> (degreeA = degreeB \<and> timeA < timeB)"
lemma allocation_by_degree_of_participation_then_by_earlier_possession_is_exclusive_and_decides_every_unequal_pair:
 fixes degreeA timeA degreeB timeB :: nat
 assumes "degreeA \<noteq> degreeB \<or> timeA \<noteq> timeB"
 shows "(prior_bodily_claim degreeA timeA degreeB timeB \<or> prior_bodily_claim degreeB timeB degreeA timeA) \<and>
   \<not> (prior_bodily_claim degreeA timeA degreeB timeB \<and> prior_bodily_claim degreeB timeB degreeA timeA)"
 using assms unfolding prior_bodily_claim_def by arith

lemma a_strictly_higher_degree_in_the_child_decides_the_transmitted_portion_independently_of_the_order_of_possession:
  fixes childDegree priorDegree childTime priorTime :: "nat"
  assumes "priorDegree < childDegree"
  shows "prior_bodily_claim childDegree childTime priorDegree priorTime"
  using assms unfolding prior_bodily_claim_def by simp

lemma equal_participation_in_two_people_gives_priority_to_the_earlier_person_on_the_articles_own_rule:
  fixes degree earlier later :: "nat"
  assumes "earlier < later"
  shows "prior_bodily_claim degree earlier degree later"
  using assms unfolding prior_bodily_claim_def by simp

lemma restoring_all_material_ever_cut_as_hair_would_imply_the_larger_claim_only_if_the_priority_rule_were_taken_in_that_material_sense:
  fixes hair other :: "'e"
    and allMatterRestored :: "'e \<Rightarrow> bool"
    and importance :: "'e \<Rightarrow> nat"
  assumes "allMatterRestored hair"
      "importance hair \<le> importance other"
      "(\<forall> x y. allMatterRestored x \<longrightarrow> importance x \<le> importance y \<longrightarrow> allMatterRestored y)"
  shows "allMatterRestored other"
  using assms by blast

lemma formation_by_the_same_soul_would_extend_to_every_historical_material_token_if_formation_of_any_sort_guaranteed_its_return:
  fixes historicalToken :: "'e"
    and informed restored :: "'e \<Rightarrow> bool"
  assumes "informed historicalToken"
      "(\<forall> p. informed p \<longrightarrow> restored p)"
  shows "restored historicalToken"
  using assms by blast

lemma defining_completeness_as_return_of_every_historical_portion_would_exclude_completeness_as_soon_as_one_portion_is_missing:
  fixes token :: "'e"
    and restored :: "'e \<Rightarrow> bool"
    and complete :: "bool"
  assumes "\<not> restored token"
      "complete \<longrightarrow> (\<forall> p. restored p)"
  shows "\<not> complete"
  using assms by blast

lemma when_distinct_historical_inputs_exceed_an_ordinary_bodys_capacity_they_cannot_all_be_accommodated_in_that_capacity:
  fixes first second capacity :: "nat"
  assumes "capacity < first + second"
  shows "\<not> first + second \<le> capacity"
  using assms by arith

lemma a_unique_destination_for_shared_material_precludes_restoring_it_to_each_person_with_whom_it_was_ever_associated:
  fixes first second material :: "'e"
    and belongs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and owner :: "'e \<Rightarrow> 'e"
  assumes "belongs material first \<and> belongs material second"
      "first \<noteq> second"
  shows "\<not> ((\<forall> p x. belongs p x \<longrightarrow> owner p = x))"
  using assms by blast

lemma replacing_lost_material_while_preserving_quantity_does_not_require_accumulating_both_the_outgoing_and_incoming_material:
  fixes retained lost replacement :: "nat"
  assumes "replacement = lost"
      "0 < lost"
  shows "retained + replacement = retained + lost \<and> retained + replacement < retained + lost + replacement"
  using assms by arith

lemma growth_into_a_new_position_and_equal_replacement_of_a_lost_position_have_different_effects_on_total_size:
  fixes initial added lost replacement :: "nat"
  assumes "0 < added"
      "lost \<le> initial"
      "replacement = lost"
  shows "initial < initial + added \<and> initial - lost + replacement = initial"
  using assms by arith

lemma the_same_named_bodily_part_can_have_a_stable_formal_place_while_its_material_description_changes:
  fixes earlier later :: "'e"
    and role token :: "'e \<Rightarrow> nat"
  assumes "role earlier = role later"
      "token earlier \<noteq> token later"
  shows "\<not> ((\<forall> x y. role x = role y \<longrightarrow> token x = token y))"
  using assms by blast

lemma determinate_placement_can_distinguish_formally_different_arrangements_of_the_same_material_quantity:
  fixes first second :: "'e"
    and amount placement :: "'e \<Rightarrow> nat"
  assumes "amount first = amount second"
      "placement first \<noteq> placement second"
  shows "\<not> ((\<forall> s t. amount s = amount t \<longrightarrow> placement s = placement t))"
  using assms by blast

end
