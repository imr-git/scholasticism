theory Aquinas_SupplementIntentionAndMaritalGoods
  imports Aquinas_SupplementOrderAndUseOfMaritalGoods
begin

lemma the_goodness_of_a_natural_movement_excludes_fault_in_the_whole_choice_only_if_no_further_ordering_is_needed:
  fixes act :: "'e"
    and naturalMovement completeMoralOrder freeFromFault :: "'e \<Rightarrow> bool"
  assumes "naturalMovement act"
      "(\<forall> x. naturalMovement x \<longrightarrow> completeMoralOrder x)"
      "(\<forall> x. completeMoralOrder x \<longrightarrow> freeFromFault x)"
  shows "freeFromFault act"
  using assms by blast

lemma avoidance_of_fornication_looks_like_an_excuse_outside_fidelity_only_if_helping_a_spouse_is_outside_rendering_what_is_due:
  fixes act :: "'e"
    and avoidsFornication underFidelity excused :: "'e \<Rightarrow> bool"
  assumes "avoidsFornication act"
      "\<not> underFidelity act"
      "(\<forall> x. avoidsFornication x \<longrightarrow> excused x)"
  shows "(\<exists> x. excused x \<and> \<not> underFidelity x)"
  using assms by blast

lemma the_absence_of_injustice_in_one_respect_excludes_all_fault_only_if_that_respect_exhausts_moral_assessment:
  fixes act :: "'e"
    and violatesJustice sinful :: "'e \<Rightarrow> bool"
  assumes "\<not> violatesJustice act"
      "(\<forall> x. sinful x \<longrightarrow> violatesJustice x)"
  shows "\<not> sinful act"
  using assms by blast

lemma a_good_kind_and_an_intended_bodily_benefit_supply_a_good_act_only_if_the_means_are_suitable_to_that_end:
  fixes act :: "'e"
    and goodInKind intendsHealth rightUse :: "'e \<Rightarrow> bool"
  assumes "goodInKind act"
      "intendsHealth act"
      "(\<forall> x. goodInKind x \<longrightarrow> intendsHealth x \<longrightarrow> rightUse x)"
  shows "rightUse act"
  using assms by blast

lemma removal_of_every_ground_of_rectitude_excludes_the_excuse_when_the_marital_goods_supply_all_its_relevant_causes:
  fixes act :: "'e"
    and relevantGood :: "'f \<Rightarrow> bool"
    and intended :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and whollyExcused :: "'e \<Rightarrow> bool"
  assumes "(\<forall> g. relevantGood g \<longrightarrow> \<not> intended act g)"
      "(\<forall> x. whollyExcused x \<longrightarrow> (\<exists> g. relevantGood g \<and> intended x g))"
  shows "\<not> whollyExcused act"
  using assms by blast

lemma the_claim_that_a_marital_act_needs_a_distinguishing_good_depends_on_its_moral_comparison_with_fornication:
  fixes marital other :: "'e"
    and groundedInGoods sinful :: "'e \<Rightarrow> bool"
  assumes "sinful other"
      "\<not> groundedInGoods marital"
      "(\<forall> x. \<not> groundedInGoods x \<longrightarrow> (sinful x \<longleftrightarrow> sinful other))"
  shows "sinful marital"
  using assms by blast

lemma only_the_two_motives_governed_by_justice_or_religion_have_the_meritorious_assessment_in_the_earlier_case_division:
  "assess_conjugal_intention motive = MeritoriousConjugalAct \<longleftrightarrow> motive = ConjugalJustice \<or> motive = ConjugalReligion"
  using the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire[of motive] by blast

lemma a_natural_impulse_can_be_good_as_natural_while_needing_actual_or_habitual_order_to_a_further_end:
  fixes act :: "'e"
    and natural actualFurtherOrder habitualFurtherOrder complete :: "'e \<Rightarrow> bool"
  assumes "natural act"
      "\<not> actualFurtherOrder act \<and> \<not> habitualFurtherOrder act"
      "(\<forall> x. complete x \<longrightarrow> actualFurtherOrder x \<or> habitualFurtherOrder x)"
  shows "natural act \<and> \<not> complete act"
  using assms by blast

lemma helping_the_spouse_and_seeking_ones_own_relief_can_have_distinct_assessments_under_the_article:
  fixes helpsSpouse relievesSelf :: "'e"
    and rendersDue whollyExcused venial :: "'e \<Rightarrow> bool"
  assumes "rendersDue helpsSpouse"
      "(\<forall> x. rendersDue x \<longrightarrow> whollyExcused x)"
      "venial relievesSelf"
      "(\<forall> x. venial x \<longrightarrow> \<not> whollyExcused x)"
  shows "whollyExcused helpsSpouse \<and> \<not> whollyExcused relievesSelf"
  using assms by blast

lemma a_due_circumstance_about_the_partner_does_not_entail_that_every_circumstance_of_the_use_is_due:
  fixes partner otherCircumstance :: "'e"
    and due :: "'e \<Rightarrow> bool"
  assumes "due partner"
      "\<not> due otherCircumstance"
  shows "due partner \<and> \<not> ((\<forall> x. due x))"
  using assms by blast

lemma a_good_end_does_not_by_itself_make_the_means_a_fitting_way_to_seek_it:
  fixes baptism :: "'e"
    and bodilyHealth :: "'f"
    and goodEnd :: "'f \<Rightarrow> bool"
    and orderedTo properUse :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "goodEnd bodilyHealth"
      "\<not> orderedTo baptism bodilyHealth"
      "(\<forall> m e. properUse m e \<longrightarrow> orderedTo m e)"
  shows "goodEnd bodilyHealth \<and> \<not> properUse baptism bodilyHealth"
  using assms by blast

lemma the_saying_attributed_to_jerome_establishes_universal_mortal_fault_only_on_an_unrestricted_reading_of_its_object:
  fixes act :: "'e"
    and aimsAtPleasure seeksAsWithProstitute condemned mortal :: "'e \<Rightarrow> bool"
  assumes "aimsAtPleasure act"
      "(\<forall> x. aimsAtPleasure x \<longrightarrow> seeksAsWithProstitute x)"
      "(\<forall> x. seeksAsWithProstitute x \<longrightarrow> condemned x)"
      "(\<forall> x. condemned x \<longrightarrow> mortal x)"
  shows "mortal act"
  using assms by blast

lemma the_generalization_about_consent_to_pleasure_requires_the_pleasure_to_be_of_an_act_that_is_itself_mortally_wrong:
  fixes act :: "'e"
    and consentsToPleasure pleasureOfMortalAct mortal :: "'e \<Rightarrow> bool"
  assumes "consentsToPleasure act"
      "pleasureOfMortalAct act"
      "(\<forall> x. consentsToPleasure x \<longrightarrow> pleasureOfMortalAct x \<longrightarrow> mortal x)"
  shows "mortal act"
  using assms by blast

lemma absence_of_actual_reference_to_god_implies_mortal_fault_only_if_it_sets_the_created_good_up_as_the_final_end:
  fixes act :: "'e"
    and activelyRefersToGod creatureAsFinalEnd mortal :: "'e \<Rightarrow> bool"
  assumes "\<not> activelyRefersToGod act"
      "(\<forall> x. \<not> activelyRefersToGod x \<longrightarrow> creatureAsFinalEnd x)"
      "(\<forall> x. creatureAsFinalEnd x \<longrightarrow> mortal x)"
  shows "mortal act"
  using assms by blast

lemma restriction_from_church_proves_mortal_sin_only_if_every_such_restriction_amounts_to_excommunication:
  fixes person :: "'e"
    and keptFromEntry excommunicated mortallyAtFault :: "'e \<Rightarrow> bool"
  assumes "keptFromEntry person"
      "(\<forall> x. keptFromEntry x \<longrightarrow> excommunicated x)"
      "(\<forall> x. excommunicated x \<longrightarrow> mortallyAtFault x)"
  shows "mortallyAtFault person"
  using assms by blast

lemma a_desire_classed_with_daily_faults_refutes_the_claim_that_each_such_act_is_mortal:
  fixes caseAtIssue :: "'e"
    and seeksPleasure dailyFault mortal :: "'e \<Rightarrow> bool"
  assumes "seeksPleasure caseAtIssue \<and> dailyFault caseAtIssue"
      "(\<forall> x. dailyFault x \<longrightarrow> \<not> mortal x)"
  shows "\<not> ((\<forall> x. seeksPleasure x \<longrightarrow> mortal x))"
  using assms by blast

lemma seeking_pleasure_in_eating_gives_an_analogy_against_always_assigning_mortal_fault_to_pleasure_as_a_motive:
  fixes foodAct maritalAct :: "'e"
    and seeksPleasure mortal :: "'e \<Rightarrow> bool"
  assumes "seeksPleasure foodAct \<and> \<not> mortal foodAct"
      "seeksPleasure maritalAct"
      "(\<forall> x y. seeksPleasure x \<longrightarrow> \<not> mortal x \<longrightarrow> seeksPleasure y \<longrightarrow> \<not> mortal y)"
  shows "\<not> mortal maritalAct"
  using assms by blast

lemma the_bounded_and_unbounded_desire_cases_retain_different_assessments_when_both_seek_pleasure:
  "assess_conjugal_intention BoundedDesire = VenialConjugalAct \<and> assess_conjugal_intention UnboundedDesire = MortalConjugalAct"
  using the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire[of BoundedDesire] the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire[of UnboundedDesire] by blast

lemma indifference_to_the_marital_relationship_is_the_feature_the_source_selects_in_the_condemned_pleasure:
  fixes person :: "'e"
    and ignoresSpousalRelation seeksAsWithProstitute :: "'e \<Rightarrow> bool"
  assumes "ignoresSpousalRelation person"
      "(\<forall> x. ignoresSpousalRelation x \<longrightarrow> seeksAsWithProstitute x)"
  shows "seeksAsWithProstitute person"
  using assms by blast

lemma the_rule_about_delight_in_a_mortally_wrong_act_does_not_apply_without_that_kind_of_underlying_act:
  fixes act :: "'e"
    and pleasureOfMortalAct consentsToItsPleasure :: "'e \<Rightarrow> bool"
  assumes "\<not> pleasureOfMortalAct act"
      "consentsToItsPleasure act"
  shows "\<not> ((\<forall> x. consentsToItsPleasure x \<longrightarrow> pleasureOfMortalAct x))"
  using assms by blast

lemma habitual_reference_to_god_and_the_absence_of_present_attention_can_coexist_without_treating_the_created_good_as_final:
  fixes person :: "'e"
    and actuallyRefers habituallyRefers treatsAsFinal seeksIndifferently :: "'e \<Rightarrow> bool"
  assumes "habituallyRefers person \<and> \<not> actuallyRefers person"
      "\<not> seeksIndifferently person"
      "(\<forall> x. treatsAsFinal x \<longrightarrow> seeksIndifferently x)"
  shows "habituallyRefers person \<and> \<not> actuallyRefers person \<and> \<not> treatsAsFinal person"
  using assms by blast

lemma temporary_unfitness_for_spiritual_exercise_does_not_identify_a_reported_restriction_as_excommunication:
  fixes person :: "'e"
    and temporarilyUnfit keptFromEntry excommunicated :: "'e \<Rightarrow> bool"
  assumes "temporarilyUnfit person"
      "(\<forall> x. temporarilyUnfit x \<longrightarrow> keptFromEntry x)"
      "\<not> excommunicated person"
  shows "\<not> ((\<forall> x. keptFromEntry x \<longrightarrow> excommunicated x))"
  using assms by blast

end
