theory Truth_Stewardship_And_Occasions_Of_Harm_Disputed
  imports Gravity_Stability_And_Apparent_Offense_Disputed
begin

lemma augustines_warning_about_a_possible_rupture_supplies_a_case_in_which_a_putative_work_of_justice_is_deferred:
  fixes spiritualGood riskOfRupture shouldPostpone :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "spiritualGood discipline"
    "riskOfRupture discipline"
    "\<forall> a. riskOfRupture a \<longrightarrow> shouldPostpone a"
  shows "\<exists> a. spiritualGood a \<and> shouldPostpone a"
  using assms by blast

lemma matthews_admonition_about_teaching_supplies_an_occasion_on_which_an_act_of_instruction_is_withheld:
  fixes actOfInstruction spiritualGood withheld :: "'a \<Rightarrow> bool"
    and lesson :: "'a"
  assumes "actOfInstruction lesson \<and> withheld lesson"
    "\<forall> a. actOfInstruction a \<longrightarrow> spiritualGood a"
  shows "\<exists> a. spiritualGood a \<and> withheld a"
  using assms by blast

lemma the_objection_takes_augustines_deferred_fraternal_correction_as_a_spiritual_good_forgone:
  fixes charitableWork spiritualGood withheld :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "charitableWork warning"
    "withheld warning"
    "\<forall> a. charitableWork a \<longrightarrow> spiritualGood a"
  shows "\<exists> a. spiritualGood a \<and> withheld a"
  using assms by blast

lemma jeromes_threefold_truth_rule_yields_the_objections_conclusion_when_a_counsel_can_be_omitted_with_all_three_preserved:
  fixes savesLifeTruth savesJusticeTruth savesTeachingTruth mayOmit :: "'a \<Rightarrow> bool"
    and counsel :: "'a"
  assumes "savesLifeTruth counsel \<and> savesJusticeTruth counsel \<and> savesTeachingTruth counsel"
    "\<forall> a. savesLifeTruth a \<longrightarrow> savesJusticeTruth a \<longrightarrow> savesTeachingTruth a \<longrightarrow> mayOmit a"
  shows "mayOmit counsel"
  using assms by blast

lemma the_proposed_trade_between_venial_and_mortal_fault_requires_the_lesser_fault_to_be_an_eligible_means:
  fixes preservesGrace preventsGraveFault mayChoose :: "'a \<Rightarrow> bool"
    and proposedAct :: "'a"
  assumes "preservesGrace proposedAct"
    "preventsGraveFault proposedAct"
    "\<forall> a. preservesGrace a \<longrightarrow> preventsGraveFault a \<longrightarrow> mayChoose a"
  shows "mayChoose proposedAct"
  using assms by blast

lemma gregorys_rule_preserves_truth_even_where_a_hearer_takes_offense_at_it:
  fixes requiresFalsehood wouldRemoveOffense mayChoose :: "'a \<Rightarrow> bool"
    and withdrawal :: "'a"
  assumes "requiresFalsehood withdrawal"
    "wouldRemoveOffense withdrawal"
    "\<forall> a. requiresFalsehood a \<longrightarrow> \<not> mayChoose a"
  shows "wouldRemoveOffense withdrawal \<and> \<not> mayChoose withdrawal"
  using assms by blast

lemma a_disciplinary_act_that_predictably_defeats_its_remedial_end_does_not_have_the_claim_supposed_in_the_objection:
  fixes increasesFault aptForRestraint requiredAsRemedy :: "'a \<Rightarrow> bool"
    and caseOfDiscipline :: "'a"
  assumes "increasesFault caseOfDiscipline"
    "\<forall> a. increasesFault a \<longrightarrow> \<not> aptForRestraint a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForRestraint a"
  shows "\<not> requiredAsRemedy caseOfDiscipline"
  using assms by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end)

lemma postponing_a_lesson_and_teaching_a_falsehood_have_different_objects:
  fixes delayed teachesFalse permissible :: "'a \<Rightarrow> bool"
    and laterLesson falseLesson :: "'a"
  assumes "delayed laterLesson \<and> permissible laterLesson"
    "teachesFalse falseLesson"
    "\<forall> a. teachesFalse a \<longrightarrow> \<not> permissible a"
  shows "delayed laterLesson \<and> permissible laterLesson \<and> \<not> permissible falseLesson"
  using assms by blast

lemma a_correction_foreseen_to_frustrate_amendment_is_outside_the_obligation_under_its_description_as_a_remedy:
  fixes worsens aptForAmendment requiredAsRemedy :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "worsens warning"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> requiredAsRemedy warning"
  using assms by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end)

lemma a_vow_or_an_obligation_of_office_can_make_a_counsel_or_work_of_mercy_due_to_the_person_concerned:
  fixes vowed owedByOffice necessaryHere mayOmit :: "'a \<Rightarrow> bool"
    and counsel instruction :: "'a"
  assumes "vowed counsel"
    "owedByOffice instruction"
    "\<forall> a. vowed a \<longrightarrow> necessaryHere a"
    "\<forall> a. owedByOffice a \<longrightarrow> necessaryHere a"
    "\<forall> a. necessaryHere a \<longrightarrow> \<not> mayOmit a"
  shows "\<not> mayOmit counsel \<and> \<not> mayOmit instruction"
  using assms by blast

lemma a_fitting_reason_for_a_lighthearted_remark_can_change_the_classification_of_the_remark:
  fixes aptlyReasoned idle venialThroughIdleness :: "'a \<Rightarrow> bool"
    and aptRemark :: "'a"
  assumes "aptlyReasoned aptRemark"
    "\<forall> a. aptlyReasoned a \<longrightarrow> \<not> idle a"
    "\<forall> a. venialThroughIdleness a \<longrightarrow> idle a"
  shows "\<not> venialThroughIdleness aptRemark"
  using assms by blast

lemma the_order_of_love_favors_the_neighbors_spiritual_good_given_discretion_over_a_lesser_temporal_good:
  fixes preferredTo giveUpFor :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and spiritual temporal :: "'g"
  assumes "preferredTo spiritual temporal"
    "\<forall> g h. preferredTo g h \<longrightarrow> giveUpFor h g"
  shows "giveUpFor temporal spiritual"
  using assms by blast

lemma the_objection_applies_jeromes_rule_to_every_temporal_good_by_supposing_each_can_be_given_up_without_loss_of_truth:
  fixes temporal savesTripleTruth relinquishable :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. temporal g \<longrightarrow> savesTripleTruth g"
    "\<forall> g. savesTripleTruth g \<longrightarrow> relinquishable g"
  shows "\<forall> g. temporal g \<longrightarrow> relinquishable g"
  using assms by blast

lemma the_objection_from_pauls_abstinence_extends_the_example_of_food_to_goods_ranked_as_less_necessary:
  fixes lessNecessary :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and mayRelinquish :: "'g \<Rightarrow> bool"
    and food other :: "'g"
  assumes "mayRelinquish food"
    "lessNecessary other food"
    "\<forall> x y. lessNecessary x y \<longrightarrow> mayRelinquish y \<longrightarrow> mayRelinquish x"
  shows "mayRelinquish other"
  using assms by blast

lemma reading_matthew_and_first_corinthians_as_excluding_every_legal_claim_would_remove_that_means_of_recovery:
  fixes seeksJudgment recoveryBySuit permitted :: "'a \<Rightarrow> bool"
    and claim :: "'a"
  assumes "recoveryBySuit claim"
    "\<forall> a. recoveryBySuit a \<longrightarrow> seeksJudgment a"
    "\<forall> a. seeksJudgment a \<longrightarrow> \<not> permitted a"
  shows "\<not> permitted claim"
  using assms by blast

lemma the_objection_from_pauls_stipend_requires_its_renunciation_to_extend_to_other_temporal_claims:
  fixes moreCloselyAttached :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and forgone :: "'g \<Rightarrow> bool"
    and stipend other :: "'g"
  assumes "forgone stipend"
    "moreCloselyAttached stipend other"
    "\<forall> x y. moreCloselyAttached x y \<longrightarrow> forgone x \<longrightarrow> forgone y"
  shows "forgone other"
  using assms by blast

lemma the_case_of_thomas_of_canterbury_counts_against_a_universal_duty_to_renounce_any_disputed_possession:
  fixes provokesOffense requiredToRenounce :: "'g \<Rightarrow> bool"
    and churchGoods :: "'g"
  assumes "provokesOffense churchGoods"
    "\<not> requiredToRenounce churchGoods"
  shows "\<not> (\<forall> g. provokesOffense g \<longrightarrow> requiredToRenounce g)"
  using assms by blast

lemma a_stewards_duty_toward_another_persons_goods_limits_what_the_steward_can_donate_as_a_personal_possession:
  fixes belongsToAnother uncommissioned mayGiveAsOwn :: "'g \<Rightarrow> bool"
    and entrusted :: "'g"
  assumes "belongsToAnother entrusted"
    "uncommissioned entrusted"
    "\<forall> g. belongsToAnother g \<longrightarrow> uncommissioned g \<longrightarrow> \<not> mayGiveAsOwn g"
  shows "\<not> mayGiveAsOwn entrusted"
  using assms by (rule augustines_restriction_to_ones_own_goods_applies_when_an_uncommissioned_disposition_would_be_of_anothers_property)

lemma a_waiver_that_harms_the_truth_of_justice_fails_jeromes_condition:
  fixes harmsJustice preservesTripleTruth meetsJeromesRule :: "'a \<Rightarrow> bool"
    and waiver :: "'a"
  assumes "harmsJustice waiver"
    "\<forall> a. harmsJustice a \<longrightarrow> \<not> preservesTripleTruth a"
    "\<forall> a. meetsJeromesRule a \<longrightarrow> preservesTripleTruth a"
  shows "\<not> meetsJeromesRule waiver"
  using assms by blast

lemma abstinence_from_one_kind_of_food_is_compatible_with_obtaining_necessary_nourishment_from_another:
  fixes consumes :: "'f \<Rightarrow> bool"
    and meat alternative :: "'f"
  assumes "\<not> consumes meat"
    "consumes alternative"
  shows "(\<exists> f. consumes f) \<and> meat \<noteq> alternative"
  using assms by metis

lemma augustines_reading_of_readiness_to_forbear_need_not_be_a_rule_requiring_forbearance_in_every_legal_case:
  fixes readyToForgo :: "'p \<Rightarrow> bool"
    and forgoesIn :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and caseAtIssue :: "'a"
  assumes "readyToForgo person"
    "\<not> forgoesIn person caseAtIssue"
  shows "\<not> (\<forall> p. readyToForgo p \<longrightarrow> (\<forall> a. forgoesIn p a))"
  using assms by (rule a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept)

lemma temporary_noncollection_for_the_sake_of_instruction_can_coexist_with_the_underlying_stipend_being_due:
  fixes due unfamiliar temporarilyUncollected :: "'g \<Rightarrow> bool"
    and stipend :: "'g"
  assumes "due stipend"
    "unfamiliar stipend"
    "\<forall> g. due g \<longrightarrow> unfamiliar g \<longrightarrow> temporarilyUncollected g"
  shows "due stipend \<and> temporarilyUncollected stipend"
  using assms by blast

end
