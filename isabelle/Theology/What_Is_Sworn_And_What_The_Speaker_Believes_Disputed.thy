theory What_Is_Sworn_And_What_The_Speaker_Believes_Disputed
  imports What_A_Deed_Professes_And_What_A_Penalty_Shows_Disputed Perjury_And_Truth
begin

lemma jeremiahs_three_distinct_failures_of_an_oath_do_not_all_involve_a_materially_false_statement:
  "\<not> fits_jeremiahs_rule True False True \<and> \<not> fits_jeremiahs_rule True True False"
  using jeremiahs_three_conditions_have_distinct_failures_of_truth_judgment_and_justice by blast

lemma the_syllogistic_analogy_ranks_the_confirming_principle_above_the_thing_confirmed:
  fixes priorAsPrinciple priorInMoralDescription :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and witness assertion :: "'f"
  assumes "priorAsPrinciple witness assertion"
    "\<forall> a b. priorAsPrinciple a b \<longrightarrow> priorInMoralDescription a b"
  shows "priorInMoralDescription witness assertion"
  using assms by blast

lemma an_assertion_can_be_true_when_the_person_swearing_believes_it_false:
  fixes factuallyTrue speakerBelievesTrue :: "'s \<Rightarrow> bool"
    and accidentalTruth :: "'s"
  assumes "factuallyTrue accidentalTruth"
    "\<not> speakerBelievesTrue accidentalTruth"
  shows "\<not> (\<forall> s. factuallyTrue s \<longrightarrow> speakerBelievesTrue s)"
  using assms by blast

lemma the_definition_of_perjury_as_a_sworn_lie_requires_both_the_assertion_and_the_oath:
  fixes lie sworn perjury :: "'a \<Rightarrow> bool"
    and unswornAssertion :: "'a"
  assumes "lie unswornAssertion"
    "\<not> sworn unswornAssertion"
    "\<forall> a. perjury a \<longrightarrow> lie a \<and> sworn a"
  shows "lie unswornAssertion \<and> \<not> perjury unswornAssertion"
  using assms by blast

lemma the_danger_of_swearing_indiscreetly_differs_from_uttering_a_falsehood_on_this_occasion:
  fixes indiscreet atRiskOfFalsehood materiallyFalse :: "'a \<Rightarrow> bool"
    and carelessTrueOath :: "'a"
  assumes "indiscreet carelessTrueOath"
    "\<forall> a. indiscreet a \<longrightarrow> atRiskOfFalsehood a"
    "\<not> materiallyFalse carelessTrueOath"
  shows "atRiskOfFalsehood carelessTrueOath \<and> \<not> materiallyFalse carelessTrueOath"
  using assms by blast

lemma invoking_an_undue_witness_and_defeating_the_end_of_confirmation_are_different_defects:
  fixes invokesUndueWitness assertsFalsehood :: "'a \<Rightarrow> bool"
    and caseInReply :: "'a"
  assumes "invokesUndueWitness caseInReply"
    "\<not> assertsFalsehood caseInReply"
  shows "\<not> (\<forall> a. invokesUndueWitness a \<longrightarrow> assertsFalsehood a)"
  using assms by blast

definition falsity_of_affirmative_oath :: "bool \<Rightarrow> bool \<Rightarrow> (bool \<times> bool)" where
  "falsity_of_affirmative_oath factuallyTrue believedTrue = (\<not> factuallyTrue, \<not> believedTrue)"

lemma augustines_three_oaths_have_different_material_and_formal_falsity_profiles:
  "falsity_of_affirmative_oath False True = (True, False) \<and>
   falsity_of_affirmative_oath False False = (True, True) \<and>
   falsity_of_affirmative_oath True False = (False, True)"
  by (simp add: falsity_of_affirmative_oath_def)

lemma the_apparent_dilemma_of_a_wrongful_oath_requires_both_performance_and_nonperformance_to_be_wrong:
  fixes bindsToPerform withinPower justContent :: "'a \<Rightarrow> bool"
    and wrongfulAct :: "'a"
  assumes "\<forall> a. bindsToPerform a \<longrightarrow> withinPower a"
    "\<forall> a. bindsToPerform a \<longrightarrow> justContent a"
    "\<not> justContent wrongfulAct"
  shows "\<not> bindsToPerform wrongfulAct"
  by (rule a_promissory_oath_concerns_what_the_speaker_can_rightly_perform[where withinPower=withinPower and justContent=justContent]) (use assms in auto)+

lemma choosing_a_better_good_need_not_be_a_wrong_merely_because_the_speaker_had_sworn_to_omit_it:
  fixes betterChoice forbiddenByValidOath :: "'a \<Rightarrow> bool"
    and actOfCharity :: "'a"
  assumes "betterChoice actOfCharity"
    "\<not> forbiddenByValidOath actOfCharity"
  shows "\<exists> a. betterChoice a \<and> \<not> forbiddenByValidOath a"
  using assms by blast

lemma the_unduly_burdensome_command_tests_the_scope_of_a_general_promise_of_obedience:
  fixes requested moderate bindsUnderPromise :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "requested demand"
    "\<not> moderate demand"
    "\<forall> a. bindsUnderPromise a \<longrightarrow> moderate a"
  shows "\<not> (\<forall> a. requested a \<longrightarrow> bindsUnderPromise a)"
  using assms by blast

lemma a_new_citizen_and_a_new_statute_raise_distinct_questions_of_whom_and_what_an_earlier_oath_covers:
  fixes originalSwearer :: "'p \<Rightarrow> bool"
    and originallyIncluded :: "'r \<Rightarrow> bool"
    and newCitizen :: "'p"
    and newStatute :: "'r"
  assumes "\<not> originalSwearer newCitizen"
    "\<not> originallyIncluded newStatute"
  shows "\<not> ((\<forall> p. originalSwearer p) \<or> (\<forall> r. originallyIncluded r))"
  using assms by blast

lemma augustines_rejection_of_perjury_in_human_affairs_concerns_actual_instances_of_the_fault:
  fixes actualPerjury toBeRejected :: "'a \<Rightarrow> bool"
    and falseAttestation :: "'a"
  assumes "actualPerjury falseAttestation"
    "\<forall> a. actualPerjury a \<longrightarrow> toBeRejected a"
  shows "toBeRejected falseAttestation"
  using assms by blast

lemma defective_swearing_and_refusal_to_carry_out_wrongful_matter_are_different_acts:
  fixes defectiveSwearing breachesValidDuty :: "'a \<Rightarrow> bool"
    and originalOath laterRefusal :: "'a"
  assumes "defectiveSwearing originalOath"
    "\<not> breachesValidDuty laterRefusal"
  shows "defectiveSwearing originalOath \<and> \<not> breachesValidDuty laterRefusal"
  using assms by blast

lemma swearing_not_to_give_alms_does_not_make_the_later_act_of_almsgiving_a_breach_of_a_valid_prohibition:
  fixes validlyProhibited breach :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "\<not> validlyProhibited alms"
    "\<forall> a. breach a \<longrightarrow> validlyProhibited a"
  shows "\<not> breach alms"
  using assms by blast

lemma a_promise_to_do_anothers_will_is_limited_by_lawfulness_and_moderation:
  fixes lawful bearable binds :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "\<forall> a. binds a \<longrightarrow> lawful a \<and> bearable a"
    "\<not> lawful command \<or> \<not> bearable command"
  shows "\<not> binds command"
  using assms by blast

lemma the_new_citizens_civic_duty_and_the_canons_statutory_duty_do_not_depend_on_an_earlier_personal_oath:
  fixes civicDuty personallySwore :: "'p \<Rightarrow> bool"
    and statuteBinding coveredByOath :: "'r \<Rightarrow> bool"
    and newcomer :: "'p"
    and newRule :: "'r"
  assumes "civicDuty newcomer"
    "\<not> personallySwore newcomer"
    "statuteBinding newRule"
    "\<not> coveredByOath newRule"
  shows "(\<not> (\<forall> p. civicDuty p \<longrightarrow> personallySwore p)) \<and> \<not> (\<forall> r. statuteBinding r \<longrightarrow> coveredByOath r)"
  using assms by blast

end
