theory Aquinas_SupplementIndividuationAndReturn
  imports Aquinas_SupplementDissolutionAndIdentity
begin

lemma loss_of_numerical_identity_in_a_seed_analogy_transfers_only_if_the_analogy_preserves_that_feature:
  fixes seedBefore seedAfter bodyBefore bodyAfter :: "'e"
    and analogue :: "'e \<Rightarrow> 'e"
    and token :: "'e \<Rightarrow> nat"
  assumes "token seedBefore \<noteq> token seedAfter"
      "(token seedBefore \<noteq> token seedAfter) \<longrightarrow> token (analogue seedBefore) \<noteq> token (analogue seedAfter)"
      "analogue seedBefore = bodyBefore \<and> analogue seedAfter = bodyAfter"
  shows "token bodyBefore \<noteq> token bodyAfter"
  using assms by simp

lemma difference_in_condition_implies_a_different_bodily_subject_only_under_a_one_body_per_condition_assumption:
  fixes first later :: "'e"
    and soulCondition bodyId :: "'e \<Rightarrow> nat"
  assumes "soulCondition first \<noteq> soulCondition later"
      "(\<forall> x y. bodyId x = bodyId y \<longrightarrow> soulCondition x = soulCondition y)"
  shows "bodyId first \<noteq> bodyId later"
  using assms by blast

lemma indistinguishability_of_two_portions_under_a_restricted_criterion_cannot_establish_identity_of_the_body_made_from_one_when_the_other_would_fail:
  fixes old other :: "'e"
    and adequateSource :: "'e \<Rightarrow> bool"
  assumes "adequateSource old \<longleftrightarrow> adequateSource other"
      "\<not> adequateSource other"
  shows "\<not> adequateSource old"
  using assms by blast

lemma the_loss_of_an_essential_form_would_destroy_numerical_identity_if_the_form_of_mixture_were_essential_in_the_relevant_sense:
  fixes earlier later :: "'e"
    and bodyId mixtureForm :: "'e \<Rightarrow> nat"
  assumes "mixtureForm earlier \<noteq> mixtureForm later"
      "(\<forall> x y. bodyId x = bodyId y \<longrightarrow> mixtureForm x = mixtureForm y)"
  shows "bodyId earlier \<noteq> bodyId later"
  using assms by blast

lemma the_first_person_possessive_identifies_the_restored_flesh_with_the_speakers_own_under_the_reading_of_job:
  fixes speaker restored :: "'e"
    and fleshOf :: "'e \<Rightarrow> 'e"
    and seesIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "seesIn speaker restored"
      "restored = fleshOf speaker"
  shows "seesIn speaker (fleshOf speaker)"
  using assms by simp

lemma a_second_rising_of_the_very_thing_that_fell_excludes_a_distinct_substitute:
  fixes fallen substitute :: "'e"
    and properRising :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. properRising x \<longrightarrow> x = fallen)"
      "substitute \<noteq> fallen"
  shows "\<not> properRising substitute"
  using assms by blast

lemma the_same_subject_condition_in_the_definition_of_resurrection_excludes_another_human_or_a_body_of_another_kind:
  fixes former similar alien :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and properlyRestores :: "'e \<Rightarrow> bool"
  assumes "(\<forall> b. properlyRestores b \<longrightarrow> b = former)"
      "similar \<noteq> former \<and> kind similar = kind former"
      "kind alien \<noteq> kind former"
  shows "(\<not> properlyRestores similar \<and> kind similar = kind former) \<and> \<not> properlyRestores alien"
  using assms by blast

lemma the_same_subject_may_have_an_old_and_a_new_condition_while_an_analogue_changes_both_subject_and_condition:
  fixes old new :: "'e"
    and bodyId condition :: "'e \<Rightarrow> nat"
  assumes "bodyId old = bodyId new"
      "condition old \<noteq> condition new"
  shows "(bodyId old = bodyId new) \<and> \<not> ((\<forall> x y. bodyId x = bodyId y \<longrightarrow> condition x = condition y))"
  using assms by blast

lemma a_difference_of_glory_or_misery_does_not_distinguish_substantial_natures_when_the_condition_is_accidental:
  fixes before after :: "'e"
    and nature glory :: "'e \<Rightarrow> nat"
  assumes "nature before = nature after"
      "glory before \<noteq> glory after"
  shows "\<not> ((\<forall> x y. glory x \<noteq> glory y \<longrightarrow> nature x \<noteq> nature y))"
  using assms by blast

lemma different_portions_of_matter_can_share_a_form_while_retaining_a_distinct_criterion_of_material_continuity:
  fixes former current unrelated :: "'e"
    and portion formOf :: "'e \<Rightarrow> nat"
  assumes "portion current = portion former"
      "portion unrelated \<noteq> portion former"
      "formOf unrelated = formOf current"
  shows "portion current \<noteq> portion unrelated \<and> formOf unrelated = formOf current"
  using assms by auto

lemma a_supposed_prior_substantial_form_is_excluded_if_it_would_make_the_rational_souls_union_accidental:
  fixes priorSubstantial accidentalUnion mixtureDisappears :: "bool"
  assumes "priorSubstantial \<longrightarrow> accidentalUnion"
      "\<not> accidentalUnion"
      "mixtureDisappears"
  shows "\<not> priorSubstantial \<and> mixtureDisappears"
  using assms by blast

lemma a_rule_restricted_to_natural_generation_covers_the_restored_person_only_if_restoration_is_also_natural_generation:
  fixes event :: "'e"
    and generated replacement :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. generated x \<longrightarrow> replacement x)"
      "generated event"
  shows "replacement event"
  using assms by blast

lemma the_repetition_of_an_act_of_union_would_make_a_different_person_only_if_the_identity_of_the_act_were_essential_to_the_person:
  fixes first second :: "'e"
    and personId unionAct :: "'e \<Rightarrow> nat"
  assumes "unionAct first \<noteq> unionAct second"
      "(\<forall> x y. personId x = personId y \<longrightarrow> unionAct x = unionAct y)"
  shows "personId first \<noteq> personId second"
  using assms by blast

lemma loss_of_identical_sensory_powers_would_exclude_personal_identity_only_through_two_additional_identity_conditions:
  fixes first second :: "'e"
    and person animal power :: "'e \<Rightarrow> nat"
  assumes "power first \<noteq> power second"
      "(\<forall> x y. person x = person y \<longrightarrow> animal x = animal y)"
      "(\<forall> x y. animal x = animal y \<longrightarrow> power x = power y)"
  shows "person first \<noteq> person second"
  using assms by blast

lemma an_artefact_rebuilt_from_the_same_bronze_can_supply_a_counterexample_to_identifying_artistic_form_with_matter:
  fixes old new :: "'e"
    and bronze artisticForm :: "'e \<Rightarrow> nat"
  assumes "bronze old = bronze new"
      "artisticForm old \<noteq> artisticForm new"
  shows "\<not> ((\<forall> x y. bronze x = bronze y \<longrightarrow> artisticForm x = artisticForm y))"
  using assms by blast

lemma jobs_self_reference_excludes_another_person_as_the_subject_of_the_speakers_future_vision:
  fixes speaker witness :: "'e"
    and futureSeer :: "'e \<Rightarrow> bool"
  assumes "futureSeer speaker"
      "witness \<noteq> speaker"
      "(\<forall> x. futureSeer x \<longrightarrow> x = speaker)"
  shows "futureSeer speaker \<and> \<not> futureSeer witness"
  using assms by blast

lemma return_to_life_by_someone_else_would_leave_the_deceased_person_outside_the_grammatical_subject_of_reviving:
  fixes dead replacement :: "'e"
    and revives :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. revives x y \<longrightarrow> x = y)"
      "dead \<noteq> replacement"
  shows "\<not> revives dead replacement"
  using assms by blast

lemma identity_of_both_constituents_gives_the_identical_composite_in_the_hylomorphic_representation:
  fixes first later :: "'e"
    and soul body :: "'e \<Rightarrow> nat"
  assumes "soul first = soul later"
      "body first = body later"
  shows "(soul first, body first) = (soul later, body later)"
  using assms by simp

lemma a_cycle_that_produces_another_individual_of_a_species_does_not_exclude_a_restoration_that_preserves_the_subsistent_form:
  fixes parent offspring restored :: "'e"
    and species formId :: "'e \<Rightarrow> nat"
  assumes "species parent = species offspring \<and> formId parent \<noteq> formId offspring"
      "formId restored = formId parent"
  shows "formId restored \<noteq> formId offspring \<and> species parent = species offspring"
  using assms by auto

lemma distinct_acts_can_unite_numerically_identical_constituents_without_introducing_a_third_constitutive_form:
  fixes generation resurrection :: "'e"
    and soul body actId :: "'e \<Rightarrow> nat"
  assumes "soul generation = soul resurrection"
      "body generation = body resurrection"
      "actId generation \<noteq> actId resurrection"
  shows "(soul generation, body generation) = (soul resurrection, body resurrection) \<and> generation \<noteq> resurrection"
  proof -
    have pair: "(soul generation, body generation) = (soul resurrection, body resurrection)" using identity_of_both_constituents_gives_the_identical_composite_in_the_hylomorphic_representation[OF assms(1,2)] .
    with assms(3) show ?thesis by auto
  qed

lemma the_same_sensory_and_rational_soul_can_persist_without_the_same_individual_sensory_power:
  fixes before after :: "'e"
    and substantialSoul sensoryPower :: "'e \<Rightarrow> nat"
  assumes "substantialSoul before = substantialSoul after"
      "sensoryPower before \<noteq> sensoryPower after"
  shows "\<not> ((\<forall> x y. substantialSoul x = substantialSoul y \<longrightarrow> sensoryPower x = sensoryPower y))"
  using assms by blast

lemma the_same_material_and_different_artistic_form_allow_opposite_identity_verdicts_under_different_respects:
  fixes former rebuilt :: "'e"
    and material artwork :: "'e \<Rightarrow> nat"
  assumes "material former = material rebuilt"
      "artwork former \<noteq> artwork rebuilt"
  shows "\<not> ((material former = material rebuilt) \<longleftrightarrow> (artwork former = artwork rebuilt))"
  using assms by blast

end
