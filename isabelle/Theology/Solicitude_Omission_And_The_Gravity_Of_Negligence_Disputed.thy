theory Solicitude_Omission_And_The_Gravity_Of_Negligence_Disputed
  imports Neglected_Consideration_And_Abandoned_Resolutions_Disputed Prudence_And_Negligence
begin

lemma the_objection_from_diligence_treats_a_requirement_across_virtues_as_incompatible_with_a_special_act_of_reason:
  fixes virtue needsDiligence :: "'v \<Rightarrow> bool"
    and specialOffice :: "bool"
  assumes "\<forall> v. virtue v \<longrightarrow> needsDiligence v"
    "specialOffice \<longrightarrow> (\<exists> v. virtue v \<and> \<not> needsDiligence v)"
  shows "\<not> specialOffice"
  using assms by blast

lemma the_objection_from_failure_to_repent_generalizes_a_kind_of_neglect_across_every_fault:
  fixes sinful involvesNeglect :: "'a \<Rightarrow> bool"
    and specialFault :: "bool"
  assumes "\<forall> a. sinful a \<longrightarrow> involvesNeglect a"
    "specialFault \<longrightarrow> (\<exists> a. sinful a \<and> \<not> involvesNeglect a)"
  shows "\<not> specialFault"
  using assms by blast

lemma the_objection_from_matter_assumes_a_good_due_to_be_done_must_already_be_good_in_its_defective_performance:
  fixes dueGood actuallyGood negligentlyPerformed :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "negligentlyPerformed act"
    "\<forall> a. negligentlyPerformed a \<longrightarrow> \<not> actuallyGood a"
    "\<forall> a. dueGood a \<longrightarrow> actuallyGood a"
  shows "\<not> dueGood act"
  using assms by blast

lemma the_distinction_of_faults_by_negligence_and_by_contempt_can_be_instantiated_without_identifying_these_descriptions:
  fixes negligent contemptuous :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "negligent lapse \<and> \<not> contemptuous lapse"
  shows "\<not> (\<forall> a. negligent a \<longleftrightarrow> contemptuous a)"
  using assms by blast

lemma the_widespread_need_for_diligence_follows_from_the_need_for_due_acts_of_reason_in_each_virtue:
  fixes virtue needsDueReason needsDiligence :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. virtue v \<longrightarrow> needsDueReason v"
    "\<forall> v. needsDueReason v \<longrightarrow> needsDiligence v"
  shows "\<forall> v. virtue v \<longrightarrow> needsDiligence v"
  using assms by blast

lemma neglect_of_solicitude_can_recur_in_different_kinds_of_fault_without_exhausting_what_specifies_them:
  fixes faultKind :: "'a \<Rightarrow> 'k"
    and omitsSolicitude :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "omitsSolicitude first \<and> omitsSolicitude second"
    "faultKind first \<noteq> faultKind second"
  shows "\<not> (\<forall> x y. omitsSolicitude x \<longrightarrow> omitsSolicitude y \<longrightarrow> faultKind x = faultKind y)"
  using assms by blast

lemma the_object_of_negligence_can_be_due_even_when_its_performance_omits_a_required_circumstance:
  fixes due performed fitsCircumstances completelyGood :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "due task"
    "performed task"
    "\<not> fitsCircumstances task"
    "\<forall> a. completelyGood a \<longrightarrow> fitsCircumstances a"
  shows "due task \<and> performed task \<and> \<not> completelyGood task"
  using assms by blast

lemma the_objection_from_acedia_identifies_an_inward_omission_of_care_with_sluggish_execution:
  fixes opposesPrudence :: "'v \<Rightarrow> bool"
    and negligence torpor :: "'v"
  assumes "negligence = torpor"
    "\<not> opposesPrudence torpor"
  shows "\<not> opposesPrudence negligence"
  using assms by metis

lemma the_objection_about_omission_transfers_its_executive_classification_to_negligence_as_though_effect_and_cause_were_identical:
  fixes concernsPrudence :: "'v \<Rightarrow> bool"
    and negligence outwardOmission :: "'v"
  assumes "negligence = outwardOmission"
    "\<not> concernsPrudence outwardOmission"
  shows "\<not> concernsPrudence negligence"
  using assms by metis

lemma the_threefold_division_excludes_negligence_only_if_its_failure_of_command_has_already_been_ruled_out:
  fixes failureOfPrudence inCounsel inJudgment inCommand :: "'a \<Rightarrow> bool"
    and negligence :: "'a"
  assumes "\<forall> a. failureOfPrudence a \<longrightarrow> inCounsel a \<or> inJudgment a \<or> inCommand a"
    "\<not> inCounsel negligence \<and> \<not> inJudgment negligence \<and> \<not> inCommand negligence"
  shows "\<not> failureOfPrudence negligence"
  using assms by blast

lemma the_objection_from_fear_of_god_identifies_any_power_preventing_a_fault_with_its_direct_opposite:
  fixes preventsNegligence directOpposite :: "'v \<Rightarrow> bool"
    and fear prudence :: "'v"
  assumes "preventsNegligence fear"
    "\<forall> v. preventsNegligence v \<longrightarrow> directOpposite v"
    "\<forall> x y. directOpposite x \<longrightarrow> directOpposite y \<longrightarrow> x = y"
    "fear \<noteq> prudence"
  shows "\<not> directOpposite prudence"
  using assms by blast

lemma sirachs_description_of_missing_the_proper_time_connects_negligence_with_a_defect_in_prudent_attention:
  fixes missesDueTime imprudent negligent :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "missesDueTime lapse \<and> imprudent lapse"
    "\<forall> a. missesDueTime a \<longrightarrow> negligent a"
  shows "\<exists> a. imprudent a \<and> negligent a"
  using assms by blast

lemma slowness_or_lack_of_energy_in_execution_is_distinguishable_from_the_individuals_inward_care:
  fixes consideredPromptly executedPromptly :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "consideredPromptly task"
    "\<not> executedPromptly task"
  shows "\<not> (\<forall> a. consideredPromptly a \<longrightarrow> executedPromptly a)"
  using assms by blast

lemma negligence_can_be_an_inner_cause_of_an_outward_omission_while_the_omitted_work_itself_belongs_to_justice:
  fixes causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and inward opposedToJustice :: "'a \<Rightarrow> bool"
    and neglect omission :: "'a"
  assumes "causes neglect omission"
    "inward neglect \<and> \<not> inward omission"
    "opposedToJustice omission"
  shows "causes neglect omission \<and> opposedToJustice omission \<and> neglect \<noteq> omission"
  using assms by metis

lemma two_distinct_failures_can_belong_to_command_through_impeding_a_resolution_or_lacking_prompt_will:
  fixes failureAtCommand abandonsResolution lacksPromptWill :: "'v \<Rightarrow> bool"
    and inconstancy negligence :: "'v"
  assumes "failureAtCommand inconstancy \<and> abandonsResolution inconstancy"
    "failureAtCommand negligence \<and> lacksPromptWill negligence"
    "\<not> abandonsResolution negligence"
  shows "failureAtCommand inconstancy \<and> failureAtCommand negligence \<and> inconstancy \<noteq> negligence"
  using assms by metis

lemma fear_can_help_avoid_negligence_by_prompting_a_rational_act_before_the_omission:
  fixes fearsGod considers exercisesCare negligent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "fearsGod person"
    "\<forall> p. fearsGod p \<longrightarrow> considers p"
    "\<forall> p. considers p \<longrightarrow> exercisesCare p"
    "\<forall> p. exercisesCare p \<longrightarrow> \<not> negligent p"
  shows "\<not> negligent person"
  using assms by blast

lemma the_gloss_on_job_excludes_mortal_negligence_only_if_lesser_love_always_means_charity_still_present:
  fixes lesserLove charityPresent mortal :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "lesserLove lapse"
    "\<forall> a. lesserLove a \<longrightarrow> charityPresent a"
    "\<forall> a. mortal a \<longrightarrow> \<not> charityPresent a"
  shows "\<not> mortal lapse"
  using assms by blast

lemma the_objection_from_a_small_offering_assumes_its_external_size_governs_which_faults_it_can_accompany_in_remission:
  fixes cleansedWithSmallOffering mortal :: "'a \<Rightarrow> bool"
    and negligence :: "'a"
  assumes "cleansedWithSmallOffering negligence"
    "\<forall> a. mortal a \<longrightarrow> \<not> cleansedWithSmallOffering a"
  shows "\<not> mortal negligence"
  using assms by blast

lemma the_argument_from_the_sacrificial_list_needs_a_named_public_sacrifice_for_every_mortal_fault:
  fixes mortal listedSacrifice :: "'f \<Rightarrow> bool"
    and negligence :: "'f"
  assumes "\<not> listedSacrifice negligence"
    "\<forall> f. mortal f \<longrightarrow> listedSacrifice f"
  shows "\<not> mortal negligence"
  using assms by blast

lemma the_reading_of_proverbs_nineteen_takes_the_loss_of_life_as_an_instance_of_grave_negligence:
  fixes carelessOfLife readAsMortal :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "carelessOfLife lapse"
    "\<forall> a. carelessOfLife a \<longrightarrow> readAsMortal a"
  shows "\<exists> a. carelessOfLife a \<and> readAsMortal a"
  using assms by blast

definition gravely_negligent :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "gravely_negligent necessaryMatter charityLost = (necessaryMatter \<or> charityLost)"
lemma the_gravity_of_negligence_depends_on_the_matter_omitted_or_loss_of_charity_in_the_will:
  "(\<forall>m c. gravely_negligent m c = False \<longleftrightarrow> m = False \<and> c = False) \<and>
   (\<forall>c. gravely_negligent True c = True) \<and> (\<forall>m. gravely_negligent m True = True)"
  by (simp add: gravely_negligent_def)

lemma the_small_offering_in_the_gloss_may_be_joined_to_humility_and_charity:
  fixes smallOffering humbleCharity accompaniesRemissionOfGrave :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "smallOffering gift \<and> humbleCharity gift"
    "\<forall> a. humbleCharity a \<longrightarrow> accompaniesRemissionOfGrave a"
  shows "\<not> (\<forall> a. smallOffering a \<longrightarrow> \<not> accompaniesRemissionOfGrave a)"
  using assms by blast

lemma a_public_list_of_sacrifices_for_manifest_faults_need_not_identify_the_hidden_inward_fault_separately:
  fixes manifested publiclyNamed grave :: "'f \<Rightarrow> bool"
    and hiddenLapse :: "'f"
  assumes "\<not> manifested hiddenLapse"
    "\<forall> f. publiclyNamed f \<longrightarrow> manifested f"
    "grave hiddenLapse"
  shows "grave hiddenLapse \<and> \<not> publiclyNamed hiddenLapse"
  using assms by blast

end
