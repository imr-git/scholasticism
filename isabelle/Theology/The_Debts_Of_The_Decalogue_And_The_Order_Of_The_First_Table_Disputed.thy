theory The_Debts_Of_The_Decalogue_And_The_Order_Of_The_First_Table_Disputed
  imports Filial_Worship_And_Two_Correspondences_Of_The_Beatitudes_Disputed Decalogue_And_Justice Moral_Decalogue Aquinas_Names
begin

lemma the_universal_scope_of_the_laws_educational_end_need_not_be_the_immediate_scope_of_every_first_precept:
  fixes firstPrecept aimsAtAllVirtues immediatelyConcernsAll :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "firstPrecept command"
    "\<forall> c. firstPrecept c \<longrightarrow> aimsAtAllVirtues c"
    "\<forall> c. aimsAtAllVirtues c \<longrightarrow> immediatelyConcernsAll c"
  shows "immediatelyConcernsAll command"
  using assms by blast

lemma the_distinction_between_moral_and_judicial_precepts_would_exclude_justice_only_if_all_justice_precepts_were_judicial_determinations:
  fixes judicial aboutJustice :: "'c \<Rightarrow> bool"
    and precept :: "'c"
  assumes "\<not> judicial precept"
    "\<forall> c. aboutJustice c \<longrightarrow> judicial c"
  shows "\<not> aboutJustice precept"
  using assms by blast

lemma the_omission_of_particular_public_offices_challenges_the_classification_only_if_the_decalogue_must_specify_every_civic_duty:
  fixes particularCivicDuty named :: "'c \<Rightarrow> bool"
    and office :: "'c"
  assumes "particularCivicDuty office"
    "\<not> named office"
  shows "\<not> (\<forall> c. particularCivicDuty c \<longrightarrow> named c)"
  using assms by blast

lemma the_two_tables_of_love_would_exclude_immediate_acts_of_justice_only_if_end_and_object_were_exclusive:
  fixes aimsAtCharity immediatelyJust :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "aimsAtCharity command"
    "\<forall> c. aimsAtCharity c \<longrightarrow> \<not> immediatelyJust c"
  shows "\<not> immediatelyJust command"
  using assms by blast

lemma the_common_other_directed_character_of_the_ten_commands_supplies_the_contrarys_argument_for_justice:
  fixes inDecalogue directsToAnother concernsJustice :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. inDecalogue c \<longrightarrow> directsToAnother c"
    "\<forall> c. directsToAnother c \<longrightarrow> concernsJustice c"
  shows "\<forall> c. inDecalogue c \<longrightarrow> concernsJustice c"
  using assms by blast

lemma the_order_of_instruction_can_begin_with_a_manifest_debt_and_extend_to_a_further_moral_conclusion:
  fixes entails :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and selfEvident command furtherDuty :: "'p"
  assumes "entails selfEvident command"
    "entails command furtherDuty"
    "\<forall> x y z. entails x y \<longrightarrow> entails y z \<longrightarrow> entails x z"
  shows "entails selfEvident furtherDuty"
  by (rule the_decalogue_mediates_two_orders_of_inference[where command=command]) (use assms in auto)+

lemma a_judicial_determination_can_fall_under_a_moral_prohibition_while_remaining_more_specific:
  fixes falseJudgment falseWitness prohibited :: "'a \<Rightarrow> bool"
    and verdict :: "'a"
  assumes "falseJudgment verdict"
    "\<forall> a. falseJudgment a \<longrightarrow> falseWitness a"
    "\<forall> a. falseWitness a \<longrightarrow> prohibited a"
  shows "prohibited verdict"
  by (rule a_further_moral_precept_can_specify_false_witness[where falseJudgment=falseJudgment and bearsFalseWitness=falseWitness]) (use assms in auto)+

lemma variable_civic_duties_leave_room_for_particular_determinations_beneath_a_common_moral_principle:
  fixes principle :: "'p \<Rightarrow> 'c"
    and assignedAct :: "'p \<Rightarrow> 'a"
    and first second :: "'p"
  assumes "principle first = principle second"
    "assignedAct first \<noteq> assignedAct second"
  shows "\<not> (\<forall> p q. principle p = principle q \<longrightarrow> assignedAct p = assignedAct q)"
  using assms by blast

lemma the_end_of_charity_can_order_precepts_whose_immediate_acts_are_acts_of_justice:
  fixes numbered immediateJustice :: "'c \<Rightarrow> bool"
    and isEndOf :: "'e \<Rightarrow> 'c \<Rightarrow> bool"
    and charity :: "'e"
    and first second :: "'c"
  assumes "numbered first \<and> numbered second"
    "\<forall> c. numbered c \<longrightarrow> isEndOf charity c"
    "immediateJustice first \<and> immediateJustice second"
  shows "(isEndOf charity first \<and> isEndOf charity second) \<and> immediateJustice first \<and> immediateJustice second"

proof
  show "isEndOf charity first \<and> isEndOf charity second"
    by (rule an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry[where numbered=numbered]) (use assms in auto)+
  show "immediateJustice first \<and> immediateJustice second" using assms by simp
qed

lemma the_appeal_to_greater_divine_debt_does_not_determine_sentence_polarity_without_an_ordering_assumption:
  fixes higherDebt :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and affirmative :: "'c \<Rightarrow> bool"
    and divine parental :: "'c"
  assumes "higherDebt divine parental"
    "affirmative parental"
    "\<forall> a b. higherDebt a b \<longrightarrow> affirmative b \<longrightarrow> affirmative a"
  shows "affirmative divine"
  using assms by blast

lemma three_prohibitions_would_require_three_distinct_virtues_only_if_one_virtue_entailed_one_clause:
  fixes servesVirtue :: "'c \<Rightarrow> 'v"
    and first second :: "'c"
  assumes "servesVirtue first = servesVirtue second"
    "\<forall> a b. servesVirtue a = servesVirtue b \<longrightarrow> a = b"
  shows "first = second"
  using assms by blast

lemma the_objection_from_superstitions_beyond_idolatry_requires_the_principal_prohibition_to_have_only_one_application:
  fixes superstitious expresslyIdolatrous :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "superstitious other"
    "\<not> expresslyIdolatrous other"
  shows "\<not> (\<forall> a. superstitious a \<longrightarrow> expresslyIdolatrous a)"
  using assms by blast

lemma the_scriptural_form_appealed_to_in_the_contrary_is_the_negative_exclusion_explained_in_the_answer:
  fixes clingsToFalseGod readyForTrueWorship :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "clingsToFalseGod person"
    "\<forall> a. clingsToFalseGod a \<longrightarrow> \<not> readyForTrueWorship a"
  shows "\<not> readyForTrueWorship person"
  using assms by blast

lemma the_priority_of_affirmation_in_nature_does_not_make_it_the_first_requirement_in_instruction:
  fixes beforeInFormation beforeInAccount :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and removal worship :: "'a"
  assumes "beforeInFormation removal worship"
    "beforeInAccount worship removal"
    "\<forall> a b. beforeInAccount a b \<longrightarrow> \<not> beforeInAccount b a"
  shows "\<not> (\<forall> a b. beforeInFormation a b \<longrightarrow> beforeInAccount a b)"
  using assms by blast

lemma the_prohibition_of_false_worship_can_reach_worship_with_or_without_images:
  fixes falseWorship employsImage :: "'a \<Rightarrow> bool"
    and earlyRoman imageCult :: "'a"
  assumes "falseWorship earlyRoman \<and> \<not> employsImage earlyRoman"
    "falseWorship imageCult \<and> employsImage imageCult"
  shows "(\<exists> a. falseWorship a \<and> employsImage a) \<and> \<not> (\<forall> a. falseWorship a \<longrightarrow> employsImage a)"
  using assms by blast

lemma aquinas_subsumes_other_forms_of_superstition_under_the_prohibition_by_a_stated_theological_premise:
  fixes superstitious alienAllegiance prohibited :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. superstitious a \<longrightarrow> alienAllegiance a"
    "\<forall> a. alienAllegiance a \<longrightarrow> prohibited a"
  shows "\<forall> a. superstitious a \<longrightarrow> prohibited a"
  using assms by blast

lemma a_mystical_reading_about_faith_could_determine_the_order_of_the_second_precept_only_if_it_gave_the_principal_literal_sense:
  fixes subjectOf :: "'c \<Rightarrow> 's"
    and subjectPrior :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and commandPrior :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and second first :: "'c"
  assumes "subjectPrior (subjectOf second) (subjectOf first)"
    "\<forall> a b. subjectPrior (subjectOf a) (subjectOf b) \<longrightarrow> commandPrior a b"
  shows "commandPrior second first"
  using assms by blast

lemma the_breadth_of_all_acts_done_in_the_divine_name_does_not_establish_the_scope_of_the_prohibition_of_vain_invocation:
  fixes inDivineName underProhibition :: "'a \<Rightarrow> bool"
    and praise :: "'a"
  assumes "inDivineName praise"
    "\<forall> a. inDivineName a \<longrightarrow> underProhibition a"
  shows "underProhibition praise"
  using assms by blast

lemma the_objection_about_judgment_truth_and_justice_uses_three_distinct_requirements_of_an_oath:
  "\<not> fits_jeremiahs_rule True False True \<and> \<not> fits_jeremiahs_rule True True False"
  by (rule jeremiahs_three_distinct_failures_of_an_oath_do_not_all_involve_a_materially_false_statement)

lemma ranking_precepts_by_the_gravity_of_the_fault_alone_would_favor_a_prohibition_of_blasphemy:
  fixes graver priorityForNaming :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and blasphemy perjury :: "'a"
  assumes "graver blasphemy perjury"
    "\<forall> a b. graver a b \<longrightarrow> priorityForNaming a b"
  shows "priorityForNaming blasphemy perjury"
  using assms by blast

lemma the_multiple_divine_names_challenge_the_singular_command_only_if_each_name_has_a_distinct_referent:
  fixes referent :: "'g \<Rightarrow> 'e"
    and first second :: "'g"
  assumes "first \<noteq> second"
    "\<forall> a b. referent a = referent b \<longrightarrow> a = b"
  shows "referent first \<noteq> referent second"
  using assms by blast

lemma scriptural_order_can_be_explained_by_what_the_second_commandment_presupposes_of_the_first:
  fixes presupposes taughtBefore :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and dueReverence rightRecipient :: "'a"
  assumes "presupposes dueReverence rightRecipient"
    "\<forall> a b. presupposes a b \<longrightarrow> taughtBefore b a"
  shows "taughtBefore rightRecipient dueReverence"
  by (rule accepting_the_one_worshipped_precedes_honoring_that_one_duly[where presupposes=presupposes]) (use assms in auto)+

lemma the_reply_retains_the_mystical_expositions_of_the_command_and_specifies_its_literal_reading_as_an_oath_about_what_is_not:
  fixes literal mystical :: "'r \<Rightarrow> bool"
    and oathReading glossOnFaith :: "'r"
  assumes "literal oathReading"
    "mystical glossOnFaith"
    "\<not> literal glossOnFaith"
  shows "mystical glossOnFaith \<and> oathReading \<noteq> glossOnFaith"
  using assms by metis

lemma the_prohibition_has_an_immediate_application_to_oaths_and_a_wider_consequential_application_to_disordered_invocation:
  fixes disorderedOath otherDisorderedUse prohibited :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. disorderedOath a \<longrightarrow> prohibited a"
    "\<forall> a. otherDisorderedUse a \<longrightarrow> prohibited a"
  shows "\<forall> a. disorderedOath a \<or> otherDisorderedUse a \<longrightarrow> prohibited a"
  using assms by blast

lemma indiscretion_can_endanger_truth_without_making_a_particular_oath_materially_false:
  fixes rash atRisk materiallyFalse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "rash oath"
    "\<forall> a. rash a \<longrightarrow> atRisk a"
    "\<not> materiallyFalse oath"
  shows "atRisk oath \<and> \<not> materiallyFalse oath"
  by (rule the_danger_of_swearing_indiscreetly_differs_from_uttering_a_falsehood_on_this_occasion[where indiscreet=rash]) (use assms in auto)+

lemma instruction_in_common_occurrences_can_precede_instruction_in_a_rarer_more_serious_fault:
  fixes commoner graver earlierInstruction :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and perjury blasphemy :: "'a"
  assumes "commoner perjury blasphemy"
    "graver blasphemy perjury"
    "\<forall> a b. commoner a b \<longrightarrow> earlierInstruction a b"
  shows "earlierInstruction perjury blasphemy \<and> graver blasphemy perjury"
  using assms by blast

lemma one_divine_referent_can_ground_reverence_under_multiple_nonsynonymous_names:
  fixes god :: "'e"
    and first second :: "'g"
    and referent :: "'g \<Rightarrow> 'e"
    and sense :: "'g \<Rightarrow> 'f"
    and synonymous :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "referent first = god"
    "referent second = god"
    "sense first \<noteq> sense second"
    "\<forall> a b. synonymous a b \<longrightarrow> sense a = sense b"
  shows "referent first = referent second \<and> \<not> synonymous first second"
  by (rule one_referent_diverse_conceptions[where god=god and sense=sense]) (use assms in auto)+

end
