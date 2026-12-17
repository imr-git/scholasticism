theory Two_Senses_Of_Continence_And_The_Wording_Of_Ambroses_Objection_Disputed
  imports Sacrilege_And_The_Premises_Of_Aquinas_Teleological_Ranking_Disputed
begin

lemma a_separate_place_in_aristotles_division_excludes_full_virtue_only_in_the_respect_that_defines_the_division:
  fixes resists praiseworthy fullyOrdered :: "'a \<Rightarrow> bool"
    and struggle :: "'a"
  assumes "resists struggle"
    "\<forall> a. resists a \<longrightarrow> praiseworthy a"
    "\<not> fullyOrdered struggle"
  shows "\<exists> a. praiseworthy a \<and> \<not> fullyOrdered a"
  by (rule self_command_can_be_praiseworthy_while_unruly_desire_remains[where resistsUnrulyDesire=resists and praiseworthy=praiseworthy and fullyOrderedAppetite=fullyOrdered and struggle=struggle, OF assms])

lemma resisting_a_good_desire_exposes_the_difference_between_holding_back_and_virtuous_self_command:
  fixes holdsBack rightReason properContinence :: "'a \<Rightarrow> bool"
    and refusal :: "'a"
  assumes "holdsBack refusal"
    "\<not> rightReason refusal"
    "\<forall> a. properContinence a \<longrightarrow> rightReason a"
  shows "holdsBack refusal \<and> \<not> properContinence refusal"
  using assms by blast

lemma the_galatian_gloss_on_refraining_from_lawful_goods_does_not_imply_a_duty_on_everyone_to_refuse_them:
  fixes helps required counsel :: "'a \<Rightarrow> bool"
    and renunciation :: "'a"
  assumes "helps renunciation"
    "\<not> required renunciation"
    "\<forall> a. helps a \<longrightarrow> \<not> required a \<longrightarrow> counsel a"
  shows "counsel renunciation \<and> \<not> required renunciation"
  by (rule a_renunciation_that_removes_an_impediment_to_perfection_can_be_a_counsel_without_a_universal_prohibition[where furthersPerfection=helps and universallyRequired=required and counsel=counsel and renunciation=renunciation, OF assms])

lemma andronicuss_unconquered_habit_can_be_praiseworthy_without_settling_whether_all_appetite_is_ordered:
  fixes holdsFirm praiseworthy fullyOrdered :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "holdsFirm caseAtIssue"
    "\<forall> a. holdsFirm a \<longrightarrow> praiseworthy a"
    "\<not> fullyOrdered caseAtIssue"
  shows "\<exists> a. praiseworthy a \<and> \<not> fullyOrdered a"
  by (rule self_command_can_be_praiseworthy_while_unruly_desire_remains[where resistsUnrulyDesire=holdsFirm and praiseworthy=praiseworthy and fullyOrderedAppetite=fullyOrdered and struggle=caseAtIssue, OF assms])

lemma aristotles_distinction_marks_what_resistance_lacks_in_comparison_with_full_moral_virtue:
  fixes choosesRight orderedAppetite fullyTemperate :: "'a \<Rightarrow> bool"
    and struggle :: "'a"
  assumes "choosesRight struggle"
    "\<not> orderedAppetite struggle"
    "\<forall> a. fullyTemperate a \<longrightarrow> orderedAppetite a"
  shows "\<exists> a. choosesRight a \<and> \<not> fullyTemperate a"
  by (rule temperance_adds_an_ordering_of_appetite_to_the_good_choice[where choosesRight=choosesRight and orderedAppetite=orderedAppetite and fullyTemperate=fullyTemperate and resistance=struggle, OF assms])

lemma steadfastness_can_describe_both_continence_and_obstinacy_while_their_rational_standards_differ:
  fixes persists followsRightReason :: "'a \<Rightarrow> bool"
    and continent obstinate :: "'a"
  assumes "persists continent \<and> persists obstinate"
    "followsRightReason continent \<and> \<not> followsRightReason obstinate"
  shows "\<not> (\<forall> a b. persists a \<longrightarrow> persists b \<longrightarrow> (followsRightReason a \<longleftrightarrow> followsRightReason b))"
  using assms by blast

lemma the_glosss_renunciation_of_a_lawful_lesser_good_uses_the_sense_of_contemplative_dedication:
  fixes forContemplation orderedToHigherGood praiseworthy :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "forContemplation dedication"
    "\<forall> a. forContemplation a \<longrightarrow> orderedToHigherGood a"
    "\<forall> a. orderedToHigherGood a \<longrightarrow> praiseworthy a"
  shows "praiseworthy dedication"
  by (rule setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation[where forDivineContemplation=forContemplation and orderedToHigherGood=orderedToHigherGood and praiseworthy=praiseworthy and dedication=dedication, OF assms])

lemma the_objection_from_ambrose_needs_a_lexical_step_from_general_harmony_to_the_technical_virtue_of_continence:
  fixes harmonious concernsTechnicalContinence :: "'a \<Rightarrow> bool"
    and action :: "'a"
  assumes "harmonious action"
    "\<not> concernsTechnicalContinence action"
  shows "\<not> (\<forall> a. harmonious a \<longrightarrow> concernsTechnicalContinence a)"
  using assms by blast

lemma the_intensity_of_fear_or_anger_does_not_determine_the_direction_in_which_a_passion_moves:
  fixes withdraws attracts strictMatter :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "withdraws fear"
    "\<not> attracts fear"
    "\<forall> a. strictMatter a \<longrightarrow> attracts a"
  shows "\<exists> a. withdraws a \<and> \<not> strictMatter a"
  by (rule restraint_properly_concerns_a_passion_moving_toward_an_object[where repelsFromGood=withdraws and drawsTowardPleasure=attracts and continenceInStrictMatter=strictMatter and fear=fear, OF assms])

lemma ciceros_cupiditas_points_exclusively_to_gain_only_if_the_word_has_the_financial_sense_throughout:
  fixes calledCupidity financial :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "calledCupidity other \<and> \<not> financial other"
  shows "\<not> (\<forall> a. calledCupidity a \<longleftrightarrow> financial a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=calledCupidity and narrowPolitical=financial and legislativeOffice=other, OF assms])

lemma customary_frequency_of_a_word_in_one_context_is_insufficient_to_exclude_the_use_in_another:
  fixes inDomain especiallyNamed :: "'a \<Rightarrow> bool"
    and food :: "'a"
  assumes "inDomain food"
    "\<not> especiallyNamed food"
  shows "\<not> (\<forall> a. inDomain a \<longrightarrow> especiallyNamed a)"
  using assms by blast

lemma a_restriction_to_ordinary_human_appetites_requires_more_than_a_classification_by_sensory_modality:
  fixes tactile withinStrictMatter :: "'a \<Rightarrow> bool"
    and exceptional :: "'a"
  assumes "tactile exceptional"
    "\<not> withinStrictMatter exceptional"
  shows "\<not> (\<forall> a. tactile a \<longrightarrow> withinStrictMatter a)"
  using assms by blast

lemma aristotles_comparison_with_temperance_uses_the_earlier_identification_of_a_central_bodily_matter:
  fixes preserves leadingPleasure tactile :: "'a \<Rightarrow> bool"
    and food :: "'a"
  assumes "preserves food"
    "\<forall> a. preserves a \<longrightarrow> leadingPleasure a"
    "\<forall> a. leadingPleasure a \<longrightarrow> tactile a"
  shows "tactile food"
  by (rule pleasures_attending_preservation_identify_temperances_principal_sensory_matter[where preservesIndividualOrSpecies=preserves and chiefEmbodiedPleasure=leadingPleasure and involvesTouch=tactile and useOfFood=food, OF assms])

lemma the_extended_use_of_restraint_allows_a_broader_field_than_the_strict_matter_of_continence:
  fixes broad strict :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "broad other \<and> \<not> strict other"
  shows "\<not> (\<forall> a. broad a \<longleftrightarrow> strict a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broad and narrowPolitical=strict and legislativeOffice=other, OF assms])

lemma fear_calls_for_steadiness_in_pursuit_while_anger_can_be_restrained_in_a_qualified_sense:
  fixes withdraws pursues :: "'a \<Rightarrow> bool"
    and fear anger :: "'a"
  assumes "withdraws fear \<and> \<not> pursues fear"
    "pursues anger"
  shows "withdraws fear \<and> pursues anger \<and> fear \<noteq> anger"
  using assms by metis

lemma either_the_wider_use_of_continence_or_the_narrower_use_of_desire_can_accommodate_ciceros_language:
  fixes broadContinence strictAppetite fitsText :: "'i \<Rightarrow> bool"
    and reading :: "'i"
  assumes "broadContinence reading \<or> strictAppetite reading"
    "\<forall> i. broadContinence i \<longrightarrow> fitsText i"
    "\<forall> i. strictAppetite i \<longrightarrow> fitsText i"
  shows "fitsText reading"
  using assms by blast

lemma more_frequent_application_to_sexual_desire_leaves_the_food_case_in_the_aristotelian_domain:
  fixes properMatter moreFrequentlyNamed :: "'g \<Rightarrow> bool"
    and food sex :: "'g"
  assumes "properMatter food \<and> properMatter sex"
    "\<not> moreFrequentlyNamed food \<and> moreFrequentlyNamed sex"
  shows "properMatter food \<and> properMatter sex \<and> \<not> (\<forall> g. properMatter g \<longrightarrow> moreFrequentlyNamed g)"
  using assms by blast

lemma qualified_resistance_can_be_described_where_the_aristotelian_definition_of_unqualified_continence_does_not_apply:
  fixes resisted connatural strictCase :: "'a \<Rightarrow> bool"
    and exceptional :: "'a"
  assumes "resisted exceptional"
    "\<not> connatural exceptional"
    "\<forall> a. strictCase a \<longrightarrow> connatural a"
  shows "resisted exceptional \<and> \<not> strictCase exceptional"
  using assms by blast

end
