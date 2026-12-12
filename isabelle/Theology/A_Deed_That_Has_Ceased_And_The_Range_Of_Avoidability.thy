theory A_Deed_That_Has_Ceased_And_The_Range_Of_Avoidability
  imports Lombard_Repentance_And_Undivided_Conversion_Arguments The_Gift_That_Rewards_And_The_Turning_That_Prepares
begin

lemma the_summons_to_rise_before_illumination_in_ephesians_would_exclude_help_only_if_the_entire_restoration_were_already_complete:
  fixes hearer :: "'p"
    and rises respondsBeforeLight whollyRestoredBeforeLight :: "'p \<Rightarrow> bool"
  assumes "respondsBeforeLight hearer"
    "\<forall> p. respondsBeforeLight p \<longrightarrow> whollyRestoredBeforeLight p"
    "\<forall> p. whollyRestoredBeforeLight p \<longrightarrow> rises p"
  shows "whollyRestoredBeforeLight hearer \<and> rises hearer"
  using assms by blast

lemma a_person_may_begin_to_rise_by_a_moved_free_choice_without_already_possessing_complete_restoration:
  fixes hearer :: "'p"
    and tries freelyActs moved completeBeforeGift :: "'p \<Rightarrow> bool"
  assumes "tries hearer"
    "\<forall> p. tries p \<longrightarrow> freelyActs p"
    "\<forall> p. tries p \<longrightarrow> moved p"
    "\<not> completeBeforeGift hearer"
  shows "(freelyActs hearer \<and> moved hearer) \<and> \<not> (\<forall> p. tries p \<longrightarrow> completeBeforeGift p)"
  using assms by blast

lemma bodily_recovery_without_external_medicine_proves_spiritual_self_recovery_only_if_the_relevant_principle_remains_in_both:
  fixes sickBody sinner :: "'s"
    and internalPrinciple recoversUnaided :: "'s \<Rightarrow> bool"
  assumes "internalPrinciple sickBody"
    "internalPrinciple sickBody \<longrightarrow> internalPrinciple sinner"
    "\<forall> s. internalPrinciple s \<longrightarrow> recoversUnaided s"
  shows "recoversUnaided sinner"
  using assms by blast

lemma surviving_natural_reason_is_distinct_from_the_lost_principle_of_justifying_health:
  fixes agent :: "'p"
    and retainsReason retainsGrace canRestoreWithPresentPrinciples :: "'p \<Rightarrow> bool"
  assumes "retainsReason agent \<and> \<not> retainsGrace agent"
    "\<forall> p. canRestoreWithPresentPrinciples p \<longrightarrow> retainsGrace p"
  shows "(retainsReason agent \<and> \<not> canRestoreWithPresentPrinciples agent) \<and> \<not> (\<forall> p. retainsReason p \<longrightarrow> retainsGrace p)"
  using assms by blast

lemma the_cooling_of_water_and_the_return_of_a_thrown_stone_support_the_analogy_only_if_the_subjects_natural_principle_is_intact:
  fixes water agent :: "'s"
    and naturalReturn damaged :: "'s \<Rightarrow> bool"
  assumes "naturalReturn water"
    "damaged agent"
    "\<forall> x y. naturalReturn x \<longrightarrow> damaged y \<longrightarrow> naturalReturn y"
  shows "naturalReturn agent"
  using assms by blast

lemma a_return_proportionate_to_intact_nature_does_not_entail_unaided_return_to_supernatural_justice_by_wounded_nature:
  fixes nature :: "'s"
    and justice :: "'e"
    and intact :: "'s \<Rightarrow> bool"
    and connatural :: "'e \<Rightarrow> bool"
    and selfRestores :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> intact nature"
    "\<not> connatural justice"
    "\<forall> s e. selfRestores s e \<longrightarrow> intact s \<and> connatural e"
  shows "(\<not> selfRestores nature justice \<and> \<not> connatural justice) \<and> \<not> intact nature"
  using assms by blast

lemma extending_pauls_argument_from_legal_to_natural_sufficiency_requires_a_parity_principle_and_the_exclusion_of_a_vain_passion:
  fixes law nature :: "'s"
    and sufficient :: "'s \<Rightarrow> bool"
    and passionVain :: "bool"
  assumes "sufficient law \<longrightarrow> passionVain"
    "sufficient nature \<longrightarrow> sufficient law"
    "\<not> passionVain"
  shows "\<not> sufficient law \<and> \<not> sufficient nature"
  using assms by blast

lemma restoration_of_the_souls_light_the_order_of_the_will_and_remission_by_the_judge_have_separate_conditions:
  fixes penitent :: "'p"
    and rises restoredLight turns gift moved debtRemitted pardonByJudge :: "'p \<Rightarrow> bool"
  assumes "rises penitent"
    "\<forall> p. rises p \<longrightarrow> restoredLight p \<and> turns p"
    "\<forall> p. restoredLight p \<longrightarrow> gift p"
    "\<forall> p. turns p \<longrightarrow> moved p"
    "\<forall> p. rises p \<longrightarrow> debtRemitted p"
    "\<forall> p. debtRemitted p \<longrightarrow> pardonByJudge p"
  shows "(gift penitent \<and> moved penitent) \<and> pardonByJudge penitent"
proof -
  note two = recovery_from_sin_requires_both_renewal_and_motion[where rises=rises and lightRestored=restoredLight and turnsToGod=turns and habitualGift=gift and divineMotion=moved and a=penitent, OF assms(1-4)]
  from two assms(1,5,6) show ?thesis by blast
qed

lemma a_restrained_deed_in_lombards_example_of_retained_hatred_gives_a_witness_to_aquinass_distinction_between_cessation_and_recovery:
  fixes stoppedFault hatred :: "'f"
    and formerly stillPractises pardoned receivesRestraint recovered :: "'f \<Rightarrow> bool"
    and integral :: "bool"
  assumes "formerly stoppedFault"
    "\<not> stillPractises stoppedFault"
    "stillPractises hatred"
    "integral \<longrightarrow> \<not> stillPractises hatred"
    "\<forall> f. pardoned f \<longrightarrow> integral"
    "\<forall> f. formerly f \<longrightarrow> \<not> stillPractises f \<longrightarrow> receivesRestraint f"
    "\<forall> f. recovered f \<longrightarrow> pardoned f"
  shows "(receivesRestraint stoppedFault \<and> \<not> recovered stoppedFault) \<and> \<not> (\<forall> f. formerly f \<longrightarrow> \<not> stillPractises f \<longrightarrow> recovered f)"
proof -
  note caseOfHatred = ceasing_one_act_while_hatred_is_retained_can_count_as_a_gift_of_restraint_without_being_partial_absolution[where abandoned=stoppedFault and hatred=hatred and formerly=formerly and stillPractises=stillPractises and pardoned=pardoned and receivesRestraint=receivesRestraint and integral=integral, OF assms(1-6)]
  from caseOfHatred assms(1,2,7) show ?thesis by blast
qed

lemma the_principle_that_a_fault_must_be_avoidable_exempts_a_particular_act_only_if_that_very_act_is_unavoidable:
  fixes particular :: "'a"
    and culpable avoidable :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. culpable a \<longrightarrow> avoidable a"
    "\<not> avoidable particular"
  shows "\<not> culpable particular"
  using assms by blast

lemma the_absence_of_one_course_avoiding_all_faults_is_consistent_with_each_single_fault_being_avoidable:
  fixes agent :: "'p"
    and deficientInPreparation excused :: "'p \<Rightarrow> bool"
  assumes "deficientInPreparation agent"
    "\<forall> p. deficientInPreparation p \<longrightarrow> \<not> excused p"
  shows "((\<forall> event :: bool. \<exists> course :: bool. course = event) \<and> \<not> (\<exists> course :: bool. \<forall> event :: bool. course = event)) \<and> \<not> excused agent"
proof (intro conjI)
  from particular_avoidability_is_not_joint_avoidability show "\<forall> event :: bool. \<exists> course :: bool. course = event" by (rule conjunct1)
  from particular_avoidability_is_not_joint_avoidability show "\<not> (\<exists> course :: bool. \<forall> event :: bool. course = event)" by (rule conjunct2)
  from assms show "\<not> excused agent" by blast
qed

lemma corrective_address_would_be_futile_only_if_no_help_could_render_the_corrected_will_effective:
  fixes hearer :: "'p"
    and corrected usefulByItself anyBenefit :: "'p \<Rightarrow> bool"
  assumes "corrected hearer"
    "\<not> usefulByItself hearer"
    "\<forall> p. corrected p \<longrightarrow> anyBenefit p \<longrightarrow> usefulByItself p"
  shows "\<not> anyBenefit hearer"
  using assms by blast

lemma an_outward_rebuke_can_be_an_occasion_of_a_new_will_when_divine_inspiration_acts_inwardly:
  fixes helped resistant :: "'p"
    and corrected inwardlyMoved willsAmendment :: "'p \<Rightarrow> bool"
  assumes "corrected helped \<and> corrected resistant"
    "inwardlyMoved helped"
    "\<forall> p. corrected p \<longrightarrow> inwardlyMoved p \<longrightarrow> willsAmendment p"
    "\<not> willsAmendment resistant"
  shows "willsAmendment helped \<and> \<not> (\<forall> p. corrected p \<longrightarrow> willsAmendment p)"
  using assms by blast

lemma sirachs_promise_of_the_chosen_thing_establishes_personal_choice_without_by_itself_proving_an_unaided_choice_of_good:
  fixes agent :: "'p"
    and life :: "'o"
    and human :: "'p \<Rightarrow> bool"
    and chooses granted :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "human agent"
    "chooses agent life"
    "\<forall> p v. human p \<longrightarrow> chooses p v \<longrightarrow> granted p v"
  shows "granted agent life"
  using assms by blast

lemma the_gift_of_what_is_chosen_can_hold_while_the_good_choice_itself_is_aided:
  fixes hearer :: "'p"
    and willsGood receivesChosen aided :: "'p \<Rightarrow> bool"
  assumes "willsGood hearer"
    "\<forall> p. willsGood p \<longrightarrow> receivesChosen p"
    "\<forall> p. willsGood p \<longrightarrow> aided p"
  shows "(receivesChosen hearer \<and> aided hearer) \<and> \<not> (\<forall> p. receivesChosen p \<longrightarrow> \<not> aided p)"
  using assms by blast

lemma the_petition_against_temptation_presupposes_a_help_beyond_receiving_the_law_and_having_a_will:
  fixes disciple :: "'p"
    and praysAgainstTemptation needsAid unaidedSufficient :: "'p \<Rightarrow> bool"
  assumes "praysAgainstTemptation disciple"
    "\<forall> p. praysAgainstTemptation p \<longrightarrow> needsAid p"
    "\<forall> p. needsAid p \<longrightarrow> \<not> unaidedSufficient p"
  shows "needsAid disciple \<and> \<not> unaidedSufficient disciple"
  using assms by blast

lemma a_person_can_resist_a_particular_impulse_deliberately_while_a_surprise_follows_an_unreformed_practical_end:
  fixes considered :: "'o"
    and deliberates resists followsHabit fault :: "'o \<Rightarrow> bool"
  assumes "deliberates considered \<and> resists considered"
    "\<exists> t. \<not> deliberates t"
    "\<forall> t. \<not> deliberates t \<longrightarrow> followsHabit t"
    "\<forall> t. followsHabit t \<longrightarrow> fault t"
  shows "(deliberates considered \<and> resists considered) \<and> (\<exists> t. \<not> deliberates t \<and> fault t) \<and> \<not> (\<forall> t. \<not> fault t)"
  using assms by blast

end
