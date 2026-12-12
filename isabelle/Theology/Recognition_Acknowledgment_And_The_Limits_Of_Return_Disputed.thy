theory Recognition_Acknowledgment_And_The_Limits_Of_Return_Disputed
  imports Time_Intention_And_The_Free_Excess_Of_A_Thankful_Return_Disputed Ingratitude_And_Return
begin

lemma declining_to_return_a_wrongful_favor_tests_a_definition_based_on_all_unreturned_assistance:
  fixes assistance notReturned faultyOmission :: "'a \<Rightarrow> bool"
    and harmfulFavor :: "'a"
  assumes "assistance harmfulFavor"
    "notReturned harmfulFavor"
    "\<not> faultyOmission harmfulFavor"
  shows "\<not> (\<forall> a. assistance a \<longrightarrow> notReturned a \<longrightarrow> faultyOmission a)"
  using assms by blast

lemma an_involuntary_failure_of_memory_would_be_a_counterexample_to_classifying_every_lapse_as_culpable:
  fixes forgets couldAvoid guilty :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "forgets person"
    "\<not> couldAvoid person"
    "\<forall> p. guilty p \<longrightarrow> couldAvoid p"
  shows "\<not> (\<forall> p. forgets p \<longrightarrow> guilty p)"
  using assms by blast

lemma pauls_exhortation_to_owe_nothing_conflicts_with_seneca_only_if_every_kind_of_debt_is_included:
  fixes shouldDischarge shouldRetain :: "'d \<Rightarrow> bool"
    and love :: "'d"
  assumes "shouldRetain love"
    "\<forall> d. shouldRetain d \<longrightarrow> \<not> shouldDischarge d"
  shows "\<not> (\<forall> d. shouldDischarge d)"
  using assms by blast

lemma second_timothy_places_ingratitude_in_its_list_of_faults:
  fixes listedAsIngratitude listedAmongFaults :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "listedAsIngratitude conduct \<and> listedAmongFaults conduct"
  shows "\<exists> a. listedAsIngratitude a \<and> listedAmongFaults a"
  using assms by blast

lemma a_mistaken_will_to_help_can_be_acknowledged_without_owing_a_return_in_the_same_harmful_kind:
  fixes intendsGood harmful owesLikeReturn :: "'a \<Rightarrow> bool"
    and mistaken :: "'a"
  assumes "intendsGood mistaken"
    "harmful mistaken"
    "\<forall> a. owesLikeReturn a \<longrightarrow> \<not> harmful a"
  shows "intendsGood mistaken \<and> \<not> owesLikeReturn mistaken"
  using assms by blast

lemma a_grateful_recipient_without_material_means_can_still_begin_to_make_a_return:
  fixes gratefulReception hasMaterialMeans beginsReturn :: "'p \<Rightarrow> bool"
    and poor :: "'p"
  assumes "gratefulReception poor"
    "\<not> hasMaterialMeans poor"
    "\<forall> p. gratefulReception p \<longrightarrow> beginsReturn p"
  shows "beginsReturn poor \<and> \<not> hasMaterialMeans poor"
  by (rule a_poor_recipient_can_begin_to_return_a_benefit_by_gratefully_receiving_it[where gratefulReception=gratefulReception]) (use assms in auto)+

lemma the_debt_of_love_can_remain_even_after_a_return_has_been_made_to_the_benefactor:
  fixes returnMade debtOfLoveContinues :: "'t \<Rightarrow> bool"
    and occasion :: "'t"
  assumes "returnMade occasion"
    "debtOfLoveContinues occasion"
  shows "\<not> (\<forall> t. returnMade t \<longrightarrow> \<not> debtOfLoveContinues t)"
  by (rule an_ongoing_obligation_from_charity_is_compatible_with_a_finite_act_of_repayment[where occasion=occasion]) (use assms in auto)+

lemma calling_every_sin_an_act_against_the_supreme_benefactor_makes_ingratitude_general_only_on_an_extra_formal_identification:
  fixes sin againstBenefactor formalIngratitude :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> againstBenefactor a"
    "\<forall> a. againstBenefactor a \<longrightarrow> formalIngratitude a"
  shows "\<forall> a. sin a \<longrightarrow> formalIngratitude a"
  using assms by blast

lemma different_material_kinds_exclude_a_single_formal_wrong_only_if_the_formal_ground_fixes_the_material_kind:
  fixes materialKind :: "'a \<Rightarrow> 'k"
    and againstBenefactor :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "materialKind first \<noteq> materialKind second"
    "againstBenefactor first \<and> againstBenefactor second"
  shows "\<not> (\<forall> a b. againstBenefactor a \<longrightarrow> againstBenefactor b \<longrightarrow> materialKind a = materialKind b)"
  using assms by blast

lemma senecas_three_descriptions_challenge_unity_of_species_only_if_different_failures_cannot_be_grades:
  fixes description :: "'a \<Rightarrow> 'd"
    and kind :: "'a \<Rightarrow> 'k"
    and omission forgetting :: "'a"
  assumes "description omission \<noteq> description forgetting"
    "\<forall> a b. kind a = kind b \<longrightarrow> description a = description b"
  shows "kind omission \<noteq> kind forgetting"
  using assms by blast

lemma a_specific_virtue_of_gratitude_provides_the_contrarys_ground_for_classifying_its_opposed_defect:
  fixes specialVirtue :: "'v \<Rightarrow> bool"
    and contraryTo :: "'f \<Rightarrow> 'v \<Rightarrow> bool"
    and specificFault :: "'f \<Rightarrow> bool"
    and gratitude :: "'v"
    and ingratitude :: "'f"
  assumes "specialVirtue gratitude"
    "contraryTo ingratitude gratitude"
    "\<forall> f v. contraryTo f v \<longrightarrow> specialVirtue v \<longrightarrow> specificFault f"
  shows "specificFault ingratitude"
  using assms by blast

lemma a_wrong_against_the_benefactor_is_materially_related_to_ingratitude_while_formal_ingratitude_requires_contempt_for_the_benefit:
  fixes againstBenefactor contemnsBenefit formalFault :: "'a \<Rightarrow> bool"
    and otherWrong :: "'a"
  assumes "againstBenefactor otherWrong"
    "\<not> contemnsBenefit otherWrong"
    "\<forall> a. formalFault a \<longrightarrow> contemnsBenefit a"
  shows "againstBenefactor otherWrong \<and> \<not> formalFault otherWrong"
  using assms by blast

lemma a_single_formal_reason_for_ingratitude_can_be_present_in_materially_different_wrongs:
  fixes materialKind :: "'a \<Rightarrow> 'k"
    and contemptForBenefit :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "contemptForBenefit first"
    "contemptForBenefit second"
    "materialKind first \<noteq> materialKind second"
  shows "\<exists> a b. contemptForBenefit a \<and> contemptForBenefit b \<and> materialKind a \<noteq> materialKind b"
  using assms by blast

datatype grade_of_ingratitude = Fails_To_Return | Fails_To_Acknowledge | Fails_To_Recognize

fun surviving_acts :: "grade_of_ingratitude \<Rightarrow> bool \<times> bool \<times> bool" where
  "surviving_acts Fails_To_Return = (True, True, False)"
| "surviving_acts Fails_To_Acknowledge = (True, False, False)"
| "surviving_acts Fails_To_Recognize = (False, False, False)"

lemma lack_of_return_lack_of_acknowledgment_and_lack_of_recognition_can_be_modeled_as_ordered_grades_of_one_fault:
  "surviving_acts Fails_To_Return = (True, True, False) \<and>
   surviving_acts Fails_To_Acknowledge = (True, False, False) \<and>
   surviving_acts Fails_To_Recognize = (False, False, False)"
  by simp

end
