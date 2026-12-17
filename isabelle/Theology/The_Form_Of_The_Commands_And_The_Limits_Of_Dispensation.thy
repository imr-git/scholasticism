theory The_Form_Of_The_Commands_And_The_Limits_Of_Dispensation
  imports The_Content_And_Order_Of_Obligations_In_The_Two_Tables
begin

lemma having_a_virtue_and_an_opposed_vice_in_each_field_yields_paired_commands_only_under_a_rule_requiring_both_to_be_explicit:
  fixes field :: "'d"
    and hasVirtue hasVice positiveForm negativeForm :: "'d \<Rightarrow> bool"
  assumes "hasVirtue field \<and> hasVice field"
    "\<forall> d. hasVirtue d \<longrightarrow> hasVice d \<longrightarrow> positiveForm d \<and> negativeForm d"
  shows "positiveForm field \<and> negativeForm field"
  using assms by blast

lemma the_exclusion_of_black_by_white_does_not_make_every_nonblack_thing_white_and_the_same_asymmetry_limits_the_inference_from_noninjury_to_a_positive_benefit:
  fixes thirdColor :: "'c"
    and stranger :: "'p"
    and white black :: "'c \<Rightarrow> bool"
    and avoidsInjury owesBenefit :: "'p \<Rightarrow> bool"
  assumes "\<not> black thirdColor \<and> \<not> white thirdColor"
    "\<forall> c. white c \<longrightarrow> \<not> black c"
    "avoidsInjury stranger \<and> \<not> owesBenefit stranger"
  shows "(\<forall> c. white c \<longrightarrow> \<not> black c) \<and> \<not> (\<forall> c. \<not> black c \<longrightarrow> white c) \<and> \<not> (\<forall> p. avoidsInjury p \<longrightarrow> owesBenefit p)"
  using assms by blast

lemma isidores_requirement_of_a_reason_for_law_requires_a_reason_to_be_printed_in_every_precept_only_if_a_reason_must_always_be_expressed:
  fixes precept :: "'p"
    and law rational express :: "'p \<Rightarrow> bool"
  assumes "law precept"
    "\<forall> p. law p \<longrightarrow> rational p"
    "\<forall> p. rational p \<longrightarrow> express p"
  shows "express precept"
  using assms by blast

lemma a_reason_can_go_unstated_for_a_manifest_moral_duty_while_an_added_ceremonial_determination_calls_for_an_explanation:
  fixes evidentDuty sabbath images :: "'p"
    and hasReason statedReason extraDetermination :: "'p \<Rightarrow> bool"
  assumes "hasReason evidentDuty \<and> \<not> statedReason evidentDuty"
    "extraDetermination sabbath \<and> extraDetermination images"
    "\<forall> p. extraDetermination p \<longrightarrow> statedReason p"
  shows "(statedReason sabbath \<and> statedReason images) \<and> \<not> (\<forall> p. hasReason p \<longrightarrow> statedReason p)"
  using assms by blast

lemma the_latin_and_dominican_wordings_agree_on_the_fourth_command_and_distinguish_which_other_command_the_objection_names_for_a_promise:
  fixes first second fourth :: "'p"
    and latinMarked englishMarked rewardable :: "'p \<Rightarrow> bool"
  assumes "first \<noteq> second \<and> first \<noteq> fourth \<and> second \<noteq> fourth"
    "\<forall> p. latinMarked p \<longleftrightarrow> p = first \<or> p = fourth"
    "\<forall> p. englishMarked p \<longleftrightarrow> p = second \<or> p = fourth"
    "rewardable second"
  shows "(latinMarked fourth \<and> englishMarked fourth) \<and> (latinMarked first \<and> \<not> englishMarked first) \<and> (englishMarked second \<and> \<not> latinMarked second) \<and> \<not> (\<forall> p. rewardable p \<longrightarrow> latinMarked p)"
  using assms by metis

lemma the_lack_of_an_expected_return_from_aging_parents_and_the_loss_of_an_imagined_advantage_from_idols_explain_two_explicit_promises:
  fixes honor renounceIdols :: "'p"
    and noExpectedReturn forgoneApparentGain seemsCostly promise :: "'p \<Rightarrow> bool"
  assumes "noExpectedReturn honor"
    "forgoneApparentGain renounceIdols"
    "\<forall> p. noExpectedReturn p \<longrightarrow> seemsCostly p"
    "\<forall> p. forgoneApparentGain p \<longrightarrow> seemsCostly p"
    "\<forall> p. seemsCostly p \<longrightarrow> promise p"
  shows "promise honor \<and> promise renounceIdols"
  using assms by blast

lemma the_general_description_of_the_old_law_as_a_law_of_fear_entails_a_threat_in_each_clause_only_if_the_wholes_character_is_distributed:
  fixes command :: "'p"
    and inOldLaw explicitThreat :: "'p \<Rightarrow> bool"
    and usesFear :: "bool"
  assumes "inOldLaw command"
    "usesFear"
    "\<forall> p. inOldLaw p \<longrightarrow> usesFear \<longrightarrow> explicitThreat p"
  shows "explicitThreat command"
  using assms by blast

lemma the_customary_practice_of_idolatry_and_the_frequency_of_oaths_supply_different_reasons_for_a_threat_in_the_first_two_commands:
  fixes idolatry perjury :: "'f"
    and customary frequentlyOccasioned prone threat :: "'f \<Rightarrow> bool"
  assumes "customary idolatry"
    "frequentlyOccasioned perjury"
    "\<forall> f. customary f \<longrightarrow> prone f"
    "\<forall> f. frequentlyOccasioned f \<longrightarrow> prone f"
    "\<forall> f. prone f \<longrightarrow> threat f"
  shows "threat idolatry \<and> threat perjury"
  using assms by blast

lemma the_duty_to_remember_every_command_entails_an_explicit_reminder_in_every_command_only_if_retention_requires_a_textual_signal:
  fixes word :: "'p"
    and divine mustRemember mentionsMemory :: "'p \<Rightarrow> bool"
  assumes "divine word"
    "\<forall> p. divine p \<longrightarrow> mustRemember p"
    "\<forall> p. mustRemember p \<longrightarrow> mentionsMemory p"
  shows "mentionsMemory word"
  using assms by blast

lemma commemoration_of_creation_and_an_appointed_day_provide_independent_reasons_for_the_sabbath_reminder:
  fixes sabbath :: "'p"
    and commemoratesPast determinedDay callsForReminder :: "'p \<Rightarrow> bool"
  assumes "commemoratesPast sabbath"
    "determinedDay sabbath"
    "\<forall> p. commemoratesPast p \<longrightarrow> callsForReminder p"
    "\<forall> p. determinedDay p \<longrightarrow> callsForReminder p"
  shows "(commemoratesPast sabbath \<and> determinedDay sabbath \<and> callsForReminder sabbath) \<and> (\<forall> p. commemoratesPast p \<or> determinedDay p \<longrightarrow> callsForReminder p)"
  using assms by blast

lemma the_appeal_from_measure_in_creation_to_fitness_of_instruction_requires_an_analogy_between_the_two_divine_works:
  fixes creation teaching :: "'w"
    and measured fitting :: "'w \<Rightarrow> bool"
    and stronger :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "measured creation"
    "stronger teaching creation"
    "\<forall> x y. stronger x y \<longrightarrow> measured y \<longrightarrow> fitting x"
  shows "fitting teaching"
  using assms by blast

lemma a_failing_particular_application_of_natural_justice_supports_dispensability_of_a_decalogue_precept_only_if_the_failing_rule_is_one_of_its_principles:
  fixes rule :: "'p"
    and natural fails dispensable inTen :: "'p \<Rightarrow> bool"
  assumes "natural rule \<and> fails rule"
    "\<forall> p. fails p \<longrightarrow> dispensable p"
    "\<forall> p. natural p \<longrightarrow> fails p \<longrightarrow> inTen p"
  shows "\<exists> p. inTen p \<and> dispensable p"
  using assms by blast

lemma variable_modes_of_doing_justice_and_the_unfailing_obligation_of_justice_cannot_be_identified:
  fixes justice mode :: "'p"
    and holdsInAll failsSometimes :: "'p \<Rightarrow> bool"
  assumes "holdsInAll justice"
    "failsSometimes mode"
    "\<forall> p. holdsInAll p \<longrightarrow> \<not> failsSometimes p"
  shows "justice \<noteq> mode \<and> \<not> holdsInAll mode \<and> \<not> (\<forall> p. failsSometimes p \<longrightarrow> p = justice)"
  using assms by metis

lemma the_appeal_to_pauls_acting_in_the_person_of_christ_requires_plenary_delegation_to_extend_an_analogy_of_lawgivers_to_every_precept:
  fixes god prelate :: "'p"
    and rule :: "'r"
    and canExcept entrusted :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "canExcept god rule"
    "entrusted prelate rule"
    "\<forall> p r. entrusted p r \<longrightarrow> canExcept god r \<longrightarrow> canExcept p r"
  shows "canExcept prelate rule"
  using assms by blast

lemma divine_fidelity_and_the_identification_of_god_with_justice_exclude_a_permission_abolishing_its_order:
  fixes abolishesJustice deniesSelf possibleDivineAct :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. abolishesJustice d \<longrightarrow> deniesSelf d"
    "\<forall> d. possibleDivineAct d \<longrightarrow> \<not> deniesSelf d"
  shows "\<forall> d. possibleDivineAct d \<longrightarrow> \<not> abolishesJustice d"
  using assms by blast

lemma an_authorized_case_counts_as_a_dispensation_from_a_prohibition_only_if_the_prohibition_includes_that_case_under_its_moral_description:
  fixes caseAtIssue :: "'c"
    and authorized prohibitedUnderSameDescription exceptionToPrecept :: "'c \<Rightarrow> bool"
  assumes "authorized caseAtIssue"
    "prohibitedUnderSameDescription caseAtIssue"
    "\<forall> c. authorized c \<longrightarrow> prohibitedUnderSameDescription c \<longrightarrow> exceptionToPrecept c"
  shows "exceptionToPrecept caseAtIssue"
  using assms by blast

lemma the_exodus_and_hosea_examples_change_the_due_relation_needed_for_the_description_of_the_fault_while_preserving_the_prohibition_of_injustice:
  fixes exodus hosea :: "'c"
    and dueTransfer marriageEstablished theft adultery :: "'c \<Rightarrow> bool"
  assumes "dueTransfer exodus"
    "marriageEstablished hosea"
    "\<forall> c. theft c \<longrightarrow> \<not> dueTransfer c"
    "\<forall> c. adultery c \<longrightarrow> \<not> marriageEstablished c"
  shows "\<not> theft exodus \<and> \<not> adultery hosea \<and> \<not> (\<forall> c. dueTransfer c \<longrightarrow> theft c)"
  using assms by blast

lemma the_maccabean_case_would_be_a_dispensation_only_if_an_act_required_to_preserve_life_fell_under_the_sabbath_prohibition:
  fixes sabbathCase :: "'c"
    and authorized fallsUnderProhibition dispensed :: "'c \<Rightarrow> bool"
  assumes "authorized sabbathCase"
    "fallsUnderProhibition sabbathCase"
    "\<forall> c. authorized c \<longrightarrow> fallsUnderProhibition c \<longrightarrow> dispensed c"
  shows "dispensed sabbathCase"
  using assms by blast

lemma reading_the_sabbath_precept_in_light_of_human_welfare_can_exclude_a_necessary_work_from_its_scope_without_suspending_the_rule:
  fixes necessaryCase :: "'c"
    and neededForLife violatesSabbath waived :: "'c \<Rightarrow> bool"
    and ruleValid :: "bool"
  assumes "neededForLife necessaryCase"
    "\<forall> c. neededForLife c \<longrightarrow> \<not> violatesSabbath c"
    "\<forall> c. waived c \<longrightarrow> violatesSabbath c"
    "ruleValid"
  shows "(\<not> violatesSabbath necessaryCase \<and> ruleValid) \<and> \<not> waived necessaryCase"
  using assms by blast

lemma isaiahs_censure_of_breaking_the_everlasting_covenant_supplies_a_judgment_against_treating_its_essential_order_as_waivable:
  fixes removal :: "'c"
    and breaksCovenant reproved legitimate :: "'c \<Rightarrow> bool"
  assumes "breaksCovenant removal"
    "\<forall> c. breaksCovenant c \<longrightarrow> reproved c"
    "\<forall> c. reproved c \<longrightarrow> \<not> legitimate c"
  shows "reproved removal \<and> \<not> legitimate removal"
  using assms by blast

lemma a_permission_preserving_the_laws_end_and_a_permission_destroying_justice_have_different_claims_to_dispensation:
  fixes special destructive :: "'c"
    and contradicts serves permissible dispensable :: "'c \<Rightarrow> bool"
  assumes "serves special"
    "permissible special"
    "\<forall> c. serves c \<longrightarrow> permissible c \<longrightarrow> dispensable c"
    "contradicts destructive"
    "\<forall> c. contradicts c \<longrightarrow> \<not> serves c"
    "\<forall> c. dispensable c \<longrightarrow> serves c"
  shows "(dispensable special \<and> \<not> dispensable destructive) \<and> special \<noteq> destructive"
proof -
  note excl = dispensation_cannot_set_aside_the_order_of_justice_as_such[where contradictsJustice=contradicts and servesJustice=serves and legitimateDispensation=dispensable and a=destructive, OF assms(4-6)]
  from excl assms(1-3) show ?thesis by metis
qed

end
