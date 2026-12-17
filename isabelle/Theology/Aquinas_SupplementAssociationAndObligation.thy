theory Aquinas_SupplementAssociationAndObligation
  imports Aquinas_SupplementSubjectAndCauseOfCensure
begin

lemma a_spiritual_jurisdiction_would_exclude_bodily_acts_only_if_its_scope_omitted_every_bodily_means:
  fixes encounter :: "'e"
    and bodily withinScope prohibitionApplies :: "'e \<Rightarrow> bool"
  assumes "bodily encounter"
      "(\<forall> x. bodily x \<longrightarrow> \<not> withinScope x)"
      "(\<forall> x. prohibitionApplies x \<longrightarrow> withinScope x)"
  shows "\<not> prohibitionApplies encounter"
  using assms by blast

lemma a_required_act_of_charitable_aid_supplies_a_permitted_case_of_contact:
  fixes aid :: "'e"
    and urgentNeed owesAid permittedContact :: "'e \<Rightarrow> bool"
  assumes "urgentNeed aid"
      "(\<forall> x. urgentNeed x \<longrightarrow> owesAid x)"
      "(\<forall> x. owesAid x \<longrightarrow> permittedContact x)"
  shows "(\<exists> x. permittedContact x)"
  using assms a_requirement_of_charity_can_supply_an_exception_for_necessary_aid by metis

lemma pauls_table_restriction_supplies_an_example_against_blanket_permission_for_all_bodily_encounters:
  fixes sharedMeal :: "'e"
    and bodily permitted :: "'e \<Rightarrow> bool"
  assumes "bodily sharedMeal"
      "\<not> permitted sharedMeal"
  shows "\<not> ((\<forall> x. bodily x \<longrightarrow> permitted x))"
  using assms by blast

lemma authority_over_an_end_can_reach_a_bodily_means_to_that_end:
  fixes bodilyAct spiritualEnd :: "'e"
    and orderedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and underAuthority :: "'e \<Rightarrow> bool"
  assumes "orderedTo bodilyAct spiritualEnd"
      "underAuthority spiritualEnd"
      "(\<forall> x y. orderedTo x y \<longrightarrow> underAuthority y \<longrightarrow> underAuthority x)"
  shows "underAuthority bodilyAct"
  using assms by blast

lemma an_exception_for_charity_rejects_forbidding_the_contact_in_a_case_requiring_it:
  fixes caseOfNeed :: "'e"
    and owedByCharity contactForbidden :: "'e \<Rightarrow> bool"
  assumes "owedByCharity caseOfNeed"
      "(\<forall> x. owedByCharity x \<longrightarrow> \<not> contactForbidden x)"
  shows "\<not> contactForbidden caseOfNeed"
  using assms by blast

lemma the_analogy_with_a_person_outside_baptism_depends_on_distance_alone_governing_the_legal_effect_of_contact:
  fixes unbaptized censured :: "'e"
    and distance :: "'e \<Rightarrow> nat"
    and contactPenalized :: "'e \<Rightarrow> bool"
  assumes "distance censured \<le> distance unbaptized"
      "\<not> contactPenalized unbaptized"
      "(\<forall> x y. distance x \<le> distance y \<longrightarrow> contactPenalized x \<longrightarrow> contactPenalized y)"
  shows "\<not> contactPenalized censured"
  using assms by blast

lemma a_uniform_contact_rule_would_propagate_a_censure_through_two_successive_associations:
  fixes first second third :: "'e"
    and communicatesWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and censured :: "'e \<Rightarrow> bool"
  assumes "censured first"
      "communicatesWith second first \<and> communicatesWith third second"
      "(\<forall> x y. communicatesWith x y \<longrightarrow> censured y \<longrightarrow> censured x)"
  shows "censured third"
  using assms by blast

lemma a_prohibited_contact_reaches_the_participants_own_standing_under_the_contrarys_departure_rule:
  fixes participant :: "'e"
    and breaksDisciplinaryCommunion incursCensure :: "'e \<Rightarrow> bool"
  assumes "breaksDisciplinaryCommunion participant"
      "(\<forall> x. breaksDisciplinaryCommunion x \<longrightarrow> incursCensure x)"
  shows "incursCensure participant"
  using assms by blast

lemma a_rule_for_the_correction_of_subjects_need_not_extend_to_persons_outside_that_care:
  fixes subject outsider :: "'e"
    and underCorrectiveCare contactRestricted :: "'e \<Rightarrow> bool"
  assumes "underCorrectiveCare subject \<and> \<not> underCorrectiveCare outsider"
      "contactRestricted subject"
      "(\<forall> x. contactRestricted x \<longrightarrow> underCorrectiveCare x)"
  shows "contactRestricted subject \<and> \<not> contactRestricted outsider"
  using assms by blast

lemma a_lesser_censure_on_the_second_person_stops_the_automatic_chain_to_a_third:
  fixes second third :: "'e"
    and minor :: "'e \<Rightarrow> bool"
    and ordinaryContact canIncurThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "minor second"
      "ordinaryContact third second"
      "(\<forall> x y. ordinaryContact x y \<longrightarrow> minor y \<longrightarrow> \<not> canIncurThrough x y)"
  shows "\<not> canIncurThrough third second"
  using assms by blast

lemma the_argument_from_facing_death_to_mortal_guilt_requires_the_prohibition_to_be_exclusive_to_mortal_fault:
  fixes encounter :: "'e"
    and shouldAvoidEvenInDanger mortal :: "'e \<Rightarrow> bool"
  assumes "shouldAvoidEvenInDanger encounter"
      "(\<forall> x. shouldAvoidEvenInDanger x \<longrightarrow> mortal x)"
  shows "mortal encounter"
  using assms by blast

lemma the_general_rule_for_breaching_a_precept_entails_mortal_guilt_only_after_classifying_the_contact_as_a_direct_breach:
  fixes meeting :: "'e"
    and directlyContraryToPrecept mortal :: "'e \<Rightarrow> bool"
  assumes "directlyContraryToPrecept meeting"
      "(\<forall> x. directlyContraryToPrecept x \<longrightarrow> mortal x)"
  shows "mortal meeting"
  using assms by blast

lemma exclusion_from_the_eucharist_would_imply_mortal_fault_only_if_every_exclusion_required_personal_fault:
  fixes person :: "'e"
    and excludedFromEucharist personallyMortallyGuilty :: "'e \<Rightarrow> bool"
  assumes "excludedFromEucharist person"
      "(\<forall> x. excludedFromEucharist x \<longrightarrow> personallyMortallyGuilty x)"
  shows "personallyMortallyGuilty person"
  using assms by blast

lemma liability_to_major_censure_for_a_case_of_contact_does_not_classify_every_contact_as_mortal:
  fixes grave light :: "'e"
    and contact mortal :: "'e \<Rightarrow> bool"
  assumes "contact grave \<and> mortal grave"
      "contact light \<and> \<not> mortal light"
  shows "((\<exists> x. contact x \<and> mortal x)) \<and> \<not> ((\<forall> x. contact x \<longrightarrow> mortal x))"
  using assms by blast

lemma absolution_by_an_unassigned_priest_would_be_an_exception_to_a_rule_requiring_jurisdiction_for_every_mortal_case:
  fixes encounter :: "'e"
    and absolvedWithoutSpecialJurisdiction mortal :: "'e \<Rightarrow> bool"
  assumes "absolvedWithoutSpecialJurisdiction encounter"
      "(\<forall> x. mortal x \<longrightarrow> \<not> absolvedWithoutSpecialJurisdiction x)"
  shows "\<not> mortal encounter"
  using assms by blast

lemma the_customary_measure_of_penance_counters_the_universal_claim_if_it_is_not_the_measure_required_for_mortal_fault:
  fixes encounter :: "'e"
    and hasMortalMeasure mortal :: "'e \<Rightarrow> bool"
  assumes "\<not> hasMortalMeasure encounter"
      "(\<forall> x. mortal x \<longrightarrow> hasMortalMeasure x)"
  shows "\<not> mortal encounter"
  using assms by blast

lemma a_rule_of_moral_avoidance_shared_by_two_grades_does_not_identify_the_grade_of_an_act:
  fixes venialAct :: "'e"
    and avoid mortal :: "'e \<Rightarrow> bool"
  assumes "avoid venialAct"
      "\<not> mortal venialAct"
  shows "\<not> ((\<forall> x. avoid x \<longrightarrow> mortal x))"
  using assms by blast

lemma direct_participation_in_worship_and_ordinary_contact_can_have_different_moral_grades_under_the_precept:
  fixes worship ordinary :: "'e"
    and directlyViolates mortal :: "'e \<Rightarrow> bool"
  assumes "directlyViolates worship"
      "(\<forall> x. directlyViolates x \<longrightarrow> mortal x)"
      "\<not> mortal ordinary"
  shows "mortal worship \<and> \<not> mortal ordinary"
  using assms by blast

lemma a_person_without_personal_guilt_who_is_affected_by_an_interdict_refutes_the_inference_from_exclusion_to_guilt:
  fixes person :: "'e"
    and barredFromCommunion personallyGuilty :: "'e \<Rightarrow> bool"
  assumes "barredFromCommunion person"
      "\<not> personallyGuilty person"
  shows "\<not> ((\<forall> x. barredFromCommunion x \<longrightarrow> personallyGuilty x))"
  using assms by blast

lemma pertinacity_can_add_a_grave_feature_absent_from_a_single_light_contact:
  fixes isolated persistent :: "'e"
    and contact contempt mortal :: "'e \<Rightarrow> bool"
  assumes "contact isolated \<and> \<not> mortal isolated"
      "contact persistent \<and> contempt persistent"
      "(\<forall> x. contact x \<longrightarrow> contempt x \<longrightarrow> mortal x)"
  shows "mortal persistent \<and> \<not> mortal isolated"
  using assms by blast

end
