theory Aquinas_SupplementTwoForums
  imports Aquinas_SupplementGroundsForCensure
begin

lemma a_universal_priestly_key_yields_universal_power_to_censure_only_if_the_two_keys_are_identified:
  fixes priest :: "'e"
    and hasOrderKey canCensure :: "'e \<Rightarrow> bool"
  assumes "hasOrderKey priest"
      "(\<forall> x. hasOrderKey x \<longrightarrow> canCensure x)"
  shows "canCensure priest"
  using assms by blast

lemma the_higher_dignity_of_one_forum_would_confer_competence_in_another_only_with_a_cross_forum_rule:
  fixes priest :: "'e"
    and parishioner :: "'f"
    and canHearConfession canCensure :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "canHearConfession priest parishioner"
      "(\<forall> x y. canHearConfession x y \<longrightarrow> canCensure x y)"
  shows "canCensure priest parishioner"
  using assms by blast

lemma a_measure_reserved_on_account_of_risk_is_not_entrusted_to_every_priest:
  fixes ordinary :: "'e"
    and qualifiedForReservedMeasure priest :: "'e \<Rightarrow> bool"
  assumes "priest ordinary"
      "\<not> qualifiedForReservedMeasure ordinary"
  shows "\<not> ((\<forall> x. priest x \<longrightarrow> qualifiedForReservedMeasure x))"
  using assms by blast

lemma an_external_judge_can_hold_the_jurisdictional_key_while_an_ordinary_priest_has_the_key_of_order:
  fixes ordinary judge :: "'e"
    and hasOrderKey hasJudicialKey :: "'e \<Rightarrow> bool"
  assumes "hasOrderKey ordinary"
      "\<not> hasJudicialKey ordinary"
      "hasJudicialKey judge"
  shows "\<not> ((\<forall> x. hasOrderKey x \<longrightarrow> hasJudicialKey x)) \<and> hasJudicialKey judge"
  using assms by blast

lemma a_parish_priests_right_to_hear_a_penitent_does_not_entail_jurisdiction_to_hear_a_contentious_suit:
  fixes parishPriest :: "'e"
    and parishioner :: "'f"
    and canHearConfession canHearSuit mayCensure :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "canHearConfession parishPriest parishioner"
      "\<not> canHearSuit parishPriest parishioner"
      "(\<forall> x p. mayCensure x p \<longrightarrow> canHearSuit x p)"
  shows "canHearConfession parishPriest parishioner \<and> \<not> mayCensure parishPriest parishioner"
  using assms by blast

lemma a_nonpriest_is_excluded_from_censure_if_every_censure_requires_the_key_of_order:
  fixes layJudge :: "'e"
    and hasKeyOfOrder canCensure :: "'e \<Rightarrow> bool"
  assumes "\<not> hasKeyOfOrder layJudge"
      "(\<forall> x. canCensure x \<longrightarrow> hasKeyOfOrder x)"
  shows "\<not> canCensure layJudge"
  using assms by blast

lemma inability_to_absolve_in_conscience_excludes_public_censure_only_if_the_two_competences_are_nested:
  fixes judge :: "'e"
    and absolvesInConscience mayCensure :: "'e \<Rightarrow> bool"
  assumes "\<not> absolvesInConscience judge"
      "(\<forall> x. mayCensure x \<longrightarrow> absolvesInConscience x)"
  shows "\<not> mayCensure judge"
  using assms by blast

lemma a_nonordained_judicial_officer_who_censures_refutes_priestly_exclusivity_in_the_external_forum:
  fixes officer :: "'e"
    and priest mayCensure :: "'e \<Rightarrow> bool"
  assumes "mayCensure officer"
      "\<not> priest officer"
  shows "\<not> ((\<forall> x. mayCensure x \<longrightarrow> priest x))"
  using assms by blast

lemma absence_of_the_key_of_order_is_compatible_with_the_judicial_key_of_a_nonpriest:
  fixes officer :: "'e"
    and hasOrderKey hasJudicialKey :: "'e \<Rightarrow> bool"
  assumes "\<not> hasOrderKey officer"
      "hasJudicialKey officer"
  shows "\<not> ((\<forall> x. hasJudicialKey x \<longrightarrow> hasOrderKey x))"
  using assms by blast

lemma the_two_forums_are_incomparable_in_their_sets_of_authorized_agents:
  fixes pastor judge :: "'e"
    and mayAbsolve mayCensure :: "'e \<Rightarrow> bool"
  assumes "mayAbsolve pastor \<and> \<not> mayCensure pastor"
      "mayCensure judge \<and> \<not> mayAbsolve judge"
  shows "\<not> ((\<forall> x. mayAbsolve x \<longrightarrow> mayCensure x)) \<and> \<not> ((\<forall> x. mayCensure x \<longrightarrow> mayAbsolve x))"
  using assms by blast

lemma retention_of_jurisdiction_after_censure_entails_present_exercise_only_if_possession_alone_suffices:
  fixes censured :: "'e"
    and retainsJurisdiction mayExercise :: "'e \<Rightarrow> bool"
  assumes "retainsJurisdiction censured"
      "(\<forall> x. retainsJurisdiction x \<longrightarrow> mayExercise x)"
  shows "mayExercise censured"
  using assms by blast

lemma continued_capacity_to_consecrate_can_prove_capacity_to_censure_only_if_the_powers_share_their_conditions:
  fixes censured :: "'e"
    and canConsecrate canCensure :: "'e \<Rightarrow> bool"
  assumes "canConsecrate censured"
      "(\<forall> x. canConsecrate x \<longrightarrow> canCensure x)"
  shows "canCensure censured"
  using assms by blast

lemma the_image_of_a_bound_person_excludes_further_binding_under_the_proposed_spiritual_analogy:
  fixes censured :: "'e"
    and bound canBindOthers :: "'e \<Rightarrow> bool"
  assumes "bound censured"
      "(\<forall> x. bound x \<longrightarrow> \<not> canBindOthers x)"
  shows "\<not> canBindOthers censured"
  using assms by blast

lemma jurisdiction_retained_without_its_use_is_a_counterexample_to_unrestricted_exercise_from_office:
  fixes holder :: "'e"
    and retainsJurisdiction hasUse :: "'e \<Rightarrow> bool"
  assumes "retainsJurisdiction holder"
      "\<not> hasUse holder"
  shows "\<not> ((\<forall> x. retainsJurisdiction x \<longrightarrow> hasUse x))"
  using assms by blast

lemma character_validity_lawful_exercise_and_jurisdictional_use_can_have_different_values_in_one_person:
  fixes priest :: "'e"
    and consecratesValidly mayConsecrate mayCensure :: "'e \<Rightarrow> bool"
  assumes "consecratesValidly priest"
      "\<not> mayConsecrate priest"
      "\<not> mayCensure priest"
  shows "(\<exists> x. consecratesValidly x \<and> \<not> mayConsecrate x \<and> \<not> mayCensure x)"
  using assms by blast

end
