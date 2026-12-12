theory What_A_Common_Precept_Can_Determine_And_What_Counsel_Commends_Disputed
  imports Moral_Law_Fulfillment Moral_Decalogue The_Gift_Of_Firmness_And_The_Hunger_For_Justice_Disputed
begin

lemma the_greater_perfection_of_the_new_law_entails_the_same_form_of_instruction_only_given_a_transfer_rule:
  fixes morePerfect :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and hasEarlierForm :: "'l \<Rightarrow> bool"
    and oldLaw newLaw :: "'l"
  assumes "morePerfect newLaw oldLaw"
    "hasEarlierForm oldLaw"
    "\<forall> l k. morePerfect k l \<longrightarrow> hasEarlierForm l \<longrightarrow> hasEarlierForm k"
  shows "hasEarlierForm newLaw"
  using assms by blast

lemma an_affirmative_requirement_may_imply_an_exclusion_without_the_exclusion_determining_a_single_positive_act:
  fixes respondsInSpecifiedWay avoidsProhibitedChoice :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "\<forall> a. respondsInSpecifiedWay a \<longrightarrow> avoidsProhibitedChoice a"
    "avoidsProhibitedChoice occasion"
    "\<not> respondsInSpecifiedWay occasion"
  shows "(\<forall> a. respondsInSpecifiedWay a \<longrightarrow> avoidsProhibitedChoice a) \<and> \<not> (\<forall> a. avoidsProhibitedChoice a \<longrightarrow> respondsInSpecifiedWay a)"
  using assms by blast

lemma the_principal_rank_of_a_virtue_would_require_a_first_table_of_precepts_for_it_only_given_a_corresponding_rank_rule:
  fixes principal hasDecalogueCommand :: "'v \<Rightarrow> bool"
    and fortitude :: "'v"
  assumes "principal fortitude"
    "\<forall> v. principal v \<longrightarrow> hasDecalogueCommand v"
  shows "hasDecalogueCommand fortitude"
  using assms by blast

lemma the_form_of_the_scriptural_precept_of_courage_can_reflect_its_legislators_end_of_adherence_to_god:
  fixes legislativeEnd endInPrecept :: "'l \<Rightarrow> 'e"
    and divine civil :: "'l"
  assumes "\<forall> l. endInPrecept l = legislativeEnd l"
    "legislativeEnd divine \<noteq> legislativeEnd civil"
  shows "endInPrecept divine \<noteq> endInPrecept civil"
  by (rule the_end_of_a_law_specifies_the_end_of_its_precepts_of_courage[where divine=divine and civil=civil and legislativeEnd=legislativeEnd and endPrescribedForCourage=endInPrecept]) (use assms in auto)+

lemma distinct_temporal_and_spiritual_promises_can_give_different_instruction_beneath_one_ultimate_divine_end:
  fixes ultimateEnd :: "'l \<Rightarrow> 'g"
    and formOfPromise :: "'l \<Rightarrow> 'm"
    and oldLaw newLaw :: "'l"
  assumes "ultimateEnd oldLaw = ultimateEnd newLaw"
    "formOfPromise oldLaw \<noteq> formOfPromise newLaw"
  shows "ultimateEnd oldLaw = ultimateEnd newLaw \<and> oldLaw \<noteq> newLaw"
  by (rule one_end_is_compatible_with_different_modes_of_formation[where oldLaw=oldLaw and newLaw=newLaw and endOf=ultimateEnd and mode=formOfPromise]) (use assms in auto)+

datatype precept_response = Excluded_Response | First_Permitted_Response | Second_Permitted_Response
lemma a_common_prohibition_can_leave_more_than_one_permissible_response_open:
  "\<exists>x y :: precept_response. x \<noteq> Excluded_Response \<and> y \<noteq> Excluded_Response \<and> x \<noteq> y"
  by (rule exI[of _ First_Permitted_Response], rule exI[of _ Second_Permitted_Response], simp)

lemma an_obligation_of_fortitude_can_follow_in_instruction_from_a_more_manifest_debt_in_the_decalogue:
  fixes entails :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and firstPrinciple manifestDebt furtherDuty :: "'p"
  assumes "entails firstPrinciple manifestDebt"
    "entails manifestDebt furtherDuty"
    "\<forall> a b c. entails a b \<longrightarrow> entails b c \<longrightarrow> entails a c"
  shows "entails firstPrinciple furtherDuty"
  by (rule the_order_of_instruction_can_begin_with_a_manifest_debt_and_extend_to_a_further_moral_conclusion[where selfEvident=firstPrinciple and command=manifestDebt and furtherDuty=furtherDuty and entails=entails]) (use assms in auto)+

lemma a_precept_addressing_one_part_of_fortitude_extends_to_all_its_parts_only_if_their_practical_necessities_agree:
  fixes allied commanded :: "'v \<Rightarrow> bool"
    and patience magnificence :: "'v"
  assumes "allied patience \<and> allied magnificence"
    "commanded patience"
    "\<forall> a b. allied a \<longrightarrow> allied b \<longrightarrow> commanded a \<longrightarrow> commanded b"
  shows "commanded magnificence"
  using assms by blast

lemma gregorys_guardian_of_virtues_image_does_not_make_every_positive_act_of_patience_due_at_every_moment:
  fixes preservedByPatience producedByPatience :: "'v \<Rightarrow> bool"
    and existingHabit :: "'v"
  assumes "preservedByPatience existingHabit"
    "\<not> producedByPatience existingHabit"
  shows "\<not> (\<forall> v. preservedByPatience v \<longrightarrow> producedByPatience v)"
  by (rule removing_an_obstacle_to_the_exercise_of_an_existing_virtue_can_preserve_it_without_having_produced_it[where priorHabit=existingHabit and preservedByPatience=preservedByPatience and producedByPatience=producedByPatience]) (use assms in auto)+

lemma negative_wording_about_grave_danger_requires_an_additional_rule_to_determine_the_wording_of_every_affiliated_precept:
  fixes allied :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and onlyNegative :: "'v \<Rightarrow> bool"
    and patience fortitude :: "'v"
  assumes "allied patience fortitude"
    "onlyNegative fortitude"
    "\<forall> v w. allied v w \<longrightarrow> onlyNegative w \<longrightarrow> onlyNegative v"
  shows "onlyNegative patience"
  using assms by blast

lemma instruction_sufficient_for_right_living_extends_to_the_needed_acts_of_allied_virtues:
  fixes necessary taught alliedVirtueAct :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "alliedVirtueAct endurance"
    "necessary endurance"
    "\<forall> a. necessary a \<longrightarrow> taught a"
  shows "\<exists> a. alliedVirtueAct a \<and> taught a"
  by (rule completeness_of_instruction_extends_to_acts_of_allied_virtues[where act=endurance and neededForRightLiving=necessary and instructed=taught and alliedVirtueAct=alliedVirtueAct]) (use assms in auto)+

lemma patient_endurance_can_be_required_for_right_living_while_an_extraordinary_scale_of_work_is_counseled:
  fixes necessary furtherPerfection commanded counseled :: "'a \<Rightarrow> bool"
    and ordinaryPatience greatWork :: "'a"
  assumes "necessary ordinaryPatience"
    "furtherPerfection greatWork"
    "\<forall> a. necessary a \<longrightarrow> commanded a"
    "\<forall> a. furtherPerfection a \<longrightarrow> counseled a"
  shows "commanded ordinaryPatience \<and> counseled greatWork"
  by (rule precept_and_counsel_follow_different_degrees_of_necessity[where x=ordinaryPatience and y=greatWork and necessaryForOrder=necessary and furtherPerfection=furtherPerfection and commanded=commanded and counseled=counseled]) (use assms in auto)+

lemma constant_readiness_under_an_affirmative_precept_of_patience_does_not_require_its_performance_at_every_instant:
  fixes appropriate presentlyObligatory :: "'t \<Rightarrow> bool"
    and occasion :: "'t"
  assumes "\<not> appropriate occasion"
    "\<forall> t. presentlyObligatory t \<longrightarrow> appropriate t"
  shows "\<not> (\<forall> t. presentlyObligatory t)"
  by (rule an_affirmative_precept_need_not_bind_at_every_instant[where occasion=occasion and appropriate=appropriate and presentlyObligatory=presentlyObligatory]) (use assms in auto)+

lemma a_general_positive_requirement_for_ordinary_hardships_can_leave_individual_responses_to_the_gravest_dangers_underdetermined:
  fixes patientCourse :: "'a \<Rightarrow> bool"
    and thisCourse anotherCourse :: "'a"
  assumes "patientCourse thisCourse"
    "patientCourse anotherCourse"
    "thisCourse \<noteq> anotherCourse"
  shows "\<not> (\<forall> a b. patientCourse a \<longrightarrow> patientCourse b \<longrightarrow> a = b)"
  using assms by blast

end
