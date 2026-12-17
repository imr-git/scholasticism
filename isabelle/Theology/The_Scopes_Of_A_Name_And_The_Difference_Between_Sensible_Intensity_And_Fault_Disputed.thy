theory The_Scopes_Of_A_Name_And_The_Difference_Between_Sensible_Intensity_And_Fault_Disputed
  imports Comparing_States_Persons_And_The_Parables_Three_Yields_Disputed
begin

lemma augustines_language_of_satiety_and_abundance_in_the_confessions_gives_a_broader_use_of_the_term:
  fixes broad principal :: "'g \<Rightarrow> bool"
    and plenty :: "'g"
  assumes "broad plenty \<and> \<not> principal plenty"
  shows "\<not> (\<forall> g. broad g \<longleftrightarrow> principal g)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broad and narrowPolitical=principal and legislativeOffice=plenty, OF assms])

lemma the_proverb_about_wine_identifies_the_principal_matter_only_if_its_predication_is_direct:
  fixes named principal :: "'g \<Rightarrow> bool"
    and wine :: "'g"
  assumes "named wine"
    "\<not> principal wine"
  shows "\<not> (\<forall> g. named g \<longrightarrow> principal g)"
  using assms by blast

lemma a_general_use_of_libido_in_multiple_matters_can_coexist_with_a_principal_use_in_one:
  fixes broad strict :: "'g \<Rightarrow> bool"
    and other :: "'g"
  assumes "broad other \<and> \<not> strict other"
  shows "\<not> (\<forall> g. broad g \<longleftrightarrow> strict g)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broad and narrowPolitical=strict and legislativeOffice=other, OF assms])

lemma augustines_application_of_sowing_in_the_flesh_supplies_an_instance_of_the_specific_use:
  fixes applies :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
    and properMatter :: "'g \<Rightarrow> bool"
    and paulineImage :: "'t"
    and caseAtIssue :: "'g"
  assumes "applies paulineImage caseAtIssue"
    "properMatter caseAtIssue"
  shows "\<exists> g. applies paulineImage g \<and> properMatter g"
  using assms by blast

lemma the_glosss_broad_reading_of_excess_in_galatians_five_preserves_a_primary_use_by_analogy_with_temperance:
  fixes absorbs loosens specialMatter :: "'a \<Rightarrow> bool"
    and pleasure :: "'a"
  assumes "absorbs pleasure"
    "\<forall> a. absorbs a \<longrightarrow> loosens a"
    "\<forall> a. loosens a \<longrightarrow> specialMatter a"
  shows "specialMatter pleasure"
  by (rule the_restricted_sense_of_lust_depends_on_the_intensity_of_its_proper_pleasure[where stronglyAbsorbsDesire=absorbs and canLoosenRationalControl=loosens and specialMatter=specialMatter and pleasure=pleasure, OF assms])

lemma aquinas_offers_two_reasons_for_the_wording_of_proverbs_either_excess_or_an_associated_occasion:
  fixes excessive incentive described :: "'g \<Rightarrow> bool"
    and wine :: "'g"
  assumes "excessive wine \<or> incentive wine"
    "\<forall> g. excessive g \<longrightarrow> described g"
    "\<forall> g. incentive g \<longrightarrow> described g"
  shows "described wine"
  using assms by blast

lemma augustines_special_use_of_libido_can_name_a_case_within_the_more_general_use_of_appetite:
  fixes strict broadlyDesiring :: "'g \<Rightarrow> bool"
    and primary other :: "'g"
  assumes "strict primary"
    "\<forall> g. strict g \<longrightarrow> broadlyDesiring g"
    "broadlyDesiring other \<and> \<not> strict other"
  shows "(strict primary \<and> broadlyDesiring primary) \<and> \<not> (\<forall> g. broadlyDesiring g \<longrightarrow> strict g)"
  using assms by blast

lemma an_interruption_to_one_form_of_excellence_is_insufficient_to_show_the_loss_of_virtue_in_general:
  fixes good occupiesTimeForOtherGood :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "good act"
    "occupiesTimeForOtherGood act"
  shows "\<not> (\<forall> a. occupiesTimeForOtherGood a \<longrightarrow> \<not> good a)"
  using assms by blast

lemma temporarily_paused_intellectual_activity_need_not_be_a_failure_of_rational_choice:
  fixes interruptsReflection disordered :: "'a \<Rightarrow> bool"
    and sleep :: "'a"
  assumes "interruptsReflection sleep"
    "\<not> disordered sleep"
  shows "\<not> (\<forall> a. interruptsReflection a \<longrightarrow> disordered a)"
  using assms by blast

lemma the_argument_from_original_sin_requires_a_bridge_from_inherited_condition_to_personal_choice:
  fixes involvesInheritedCondition personallyGuilty :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "involvesInheritedCondition act"
    "\<not> personallyGuilty act"
  shows "\<not> (\<forall> a. involvesInheritedCondition a \<longrightarrow> personallyGuilty a)"
  using assms by blast

lemma augustines_appeal_to_the_patriarchs_offers_a_counterinstance_to_universal_condemnation:
  fixes fittingEnd due disordered :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "fittingEnd act"
    "due act"
    "\<forall> a. fittingEnd a \<longrightarrow> due a \<longrightarrow> \<not> disordered a"
  shows "\<not> disordered act"
  by (rule sexual_activity_can_be_well_ordered_in_the_authors_teleology[where forFittingGenerativeEnd=fittingEnd and dueCircumstances=due and morallyDisordered=disordered and unionAct=act, OF assms])

lemma augustines_comparison_of_martha_and_mary_preserves_the_goodness_of_the_less_preferred_work:
  fixes good :: "'a \<Rightarrow> bool"
    and preferred :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and martha mary :: "'a"
  assumes "good martha"
    "preferred mary martha"
  shows "\<not> (\<forall> x y. preferred x y \<longrightarrow> \<not> good y)"
  using assms by blast

lemma the_strength_of_sensible_pleasure_is_compatible_with_rational_measure_under_the_authors_stated_conditions:
  fixes intense fitsReason mean :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "intense act"
    "fitsReason act"
    "\<forall> a. fitsReason a \<longrightarrow> mean a"
  shows "intense act \<and> mean act"
  by (rule an_extreme_description_by_quantity_can_be_consonant_with_the_rational_mean_in_the_circumstances[where maximumInQuantity=intense and fitsReason=fitsReason and virtuousMean=mean and act=act, OF assms])

lemma augustine_distinguishes_a_condition_stemming_from_the_first_sin_from_imputing_a_present_personal_sin:
  fixes penal fitting due personalFault :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "penal act"
    "fitting act"
    "due act"
    "\<forall> a. fitting a \<longrightarrow> due a \<longrightarrow> \<not> personalFault a"
  shows "penal act \<and> \<not> personalFault act"
proof
  show "penal act" using assms(1) .
  show "\<not> personalFault act" by (rule sexual_activity_can_be_well_ordered_in_the_authors_teleology[where forFittingGenerativeEnd=fitting and dueCircumstances=due, OF assms(2,3,4)])
qed

end
