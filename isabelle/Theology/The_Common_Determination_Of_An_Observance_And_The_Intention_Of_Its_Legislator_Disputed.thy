theory The_Common_Determination_Of_An_Observance_And_The_Intention_Of_Its_Legislator_Disputed
  imports The_Fasts_Of_Isaiah_Daniel_And_Joel_And_Their_Proximate_Matter_Disputed
begin

lemma variation_of_observance_by_time_and_place_refutes_only_a_requirement_of_identical_particular_observance:
  fixes admissible selected :: "'d \<Rightarrow> bool"
    and first second :: "'d"
  assumes "admissible first \<and> admissible second"
    "selected first \<and> \<not> selected second"
  shows "first \<noteq> second \<and> \<not> (\<forall> d. admissible d \<longrightarrow> selected d)"
  by (rule a_general_requirement_can_leave_several_determinations_open[where x=first and y=second and admissible=admissible and selected=selected]) (use assms in auto)+

lemma the_objection_about_universal_mortal_fault_requires_every_outward_omission_to_be_a_culpable_transgression:
  fixes omits culpablyTransgresses incursGraveFault :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. omits p \<longrightarrow> culpablyTransgresses p"
    "\<forall> p. culpablyTransgresses p \<longrightarrow> incursGraveFault p"
  shows "\<forall> p. omits p \<longrightarrow> incursGraveFault p"
  using assms by blast

lemma augustines_warning_against_burdens_excludes_an_observance_only_if_it_falls_within_his_target_class:
  fixes servileBurden consistentWithFreedom :: "'l \<Rightarrow> bool"
    and observance :: "'l"
  assumes "servileBurden observance"
    "\<forall> l. servileBurden l \<longrightarrow> \<not> consistentWithFreedom l"
  shows "\<not> consistentWithFreedom observance"
  using assms by blast

lemma jeromes_acceptance_of_different_provincial_practices_can_ground_a_local_obligation:
  fixes binds :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
    and received :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
    and rule :: "'l"
    and region other :: "'p"
  assumes "received rule region"
    "\<forall> l p. received l p \<longrightarrow> binds l p"
    "\<not> binds rule other"
  shows "binds rule region \<and> region \<noteq> other"
  using assms by blast

lemma need_for_a_general_remedy_and_a_positive_determination_for_common_observance_answer_different_questions:
  fixes meetsAim fixedInCommunity :: "'d \<Rightarrow> bool"
    and observed alternative :: "'d"
  assumes "meetsAim observed \<and> meetsAim alternative"
    "fixedInCommunity observed \<and> \<not> fixedInCommunity alternative"
  shows "(\<exists> d. meetsAim d \<and> fixedInCommunity d) \<and> (\<exists> d. meetsAim d \<and> \<not> fixedInCommunity d)"
  by (rule a_general_reason_for_fasting_does_not_fix_all_its_observances[where chosen=observed and alternative=alternative and meetsGeneralAim=meetsAim and fixedByStatute=fixedInCommunity]) (use assms in auto)+

lemma a_reasonable_omission_outside_the_intended_scope_does_not_incur_the_gravity_ascribed_to_contempt_or_frustration_of_the_law:
  fixes omits outsideScope contempt frustratesEnd graveForBreach :: "'p \<Rightarrow> bool"
    and excused :: "'p"
  assumes "omits excused \<and> outsideScope excused"
    "\<forall> p. graveForBreach p \<longrightarrow> contempt p \<or> frustratesEnd p"
    "\<forall> p. outsideScope p \<longrightarrow> \<not> contempt p \<and> \<not> frustratesEnd p"
  shows "\<not> (\<forall> p. omits p \<longrightarrow> graveForBreach p)"
  using assms by blast

lemma an_observance_with_conciliar_and_customary_support_is_outside_the_class_augustines_warning_describes:
  fixes unwarranted conciliar customary :: "'l \<Rightarrow> bool"
    and fast :: "'l"
  assumes "conciliar fast \<and> customary fast"
    "\<forall> l. unwarranted l \<longrightarrow> \<not> conciliar l \<and> \<not> customary l"
  shows "\<not> unwarranted fast"
  using assms by blast

lemma deriving_ecclesiastical_authority_from_luke_ten_does_not_fix_the_personal_scope_of_every_determinate_rule:
  fixes authoritative :: "'l \<Rightarrow> bool"
    and within binds :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
    and rule :: "'l"
  assumes "authoritative rule"
    "\<forall> p. within rule p"
    "\<forall> l p. authoritative l \<longrightarrow> within l p \<longrightarrow> binds l p"
  shows "\<forall> p. binds rule p"
  using assms by blast

lemma joels_inclusion_of_children_in_the_assembly_gives_a_fasting_obligation_only_if_assembly_and_observance_are_identified:
  fixes includedInAssembly subjectToObservance :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "includedInAssembly child"
    "\<forall> p. includedInAssembly p \<longrightarrow> subjectToObservance p"
  shows "subjectToObservance child"
  using assms by blast

lemma the_priority_of_spiritual_duties_excludes_a_claim_for_labor_only_if_the_labor_is_merely_optional_or_temporal_in_the_relevant_sense:
  fixes externalWork necessaryForHigherDuty merelyOptional :: "'a \<Rightarrow> bool"
    and labor :: "'a"
  assumes "externalWork labor"
    "necessaryForHigherDuty labor"
    "\<forall> a. necessaryForHigherDuty a \<longrightarrow> \<not> merelyOptional a"
  shows "\<exists> a. externalWork a \<and> \<not> merelyOptional a"
  using assms by blast

lemma privation_by_necessity_does_not_establish_a_voluntary_intention_to_undertake_that_privation:
  fixes hasNotEaten deliberatelyFasts :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasNotEaten person"
    "\<not> deliberatelyFasts person"
  shows "\<not> (\<forall> p. hasNotEaten p \<longrightarrow> deliberatelyFasts p)"
  by (rule a_persons_merely_not_having_eaten_before_a_meal_is_insufficient_to_attribute_a_deliberate_act_of_virtue[where person=person and hasNotEaten=hasNotEaten and deliberatelyFasts=deliberatelyFasts]) (use assms in auto)+

lemma the_argument_from_the_bridegroom_in_luke_five_requires_the_promised_presence_to_be_the_sense_relevant_to_the_prohibition:
  fixes just spirituallyAccompanied accompaniedInTheSaying obliged :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. just p \<longrightarrow> spirituallyAccompanied p"
    "\<forall> p. spirituallyAccompanied p \<longrightarrow> accompaniedInTheSaying p"
    "\<forall> p. accompaniedInTheSaying p \<longrightarrow> \<not> obliged p"
  shows "\<forall> p. just p \<longrightarrow> \<not> obliged p"
  using assms by blast

lemma a_rule_binding_under_positive_institution_can_exclude_a_case_with_an_evident_impediment:
  fixes impediment intended obliged :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "impediment person"
    "\<forall> p. impediment p \<longrightarrow> \<not> intended p"
    "\<forall> p. obliged p \<longrightarrow> intended p"
  shows "\<not> obliged person"
  by (rule an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention[where person=person and evidentImpediment=impediment and intendedSubject=intended and obligedInThisCase=obliged]) (use assms in auto)+

lemma a_call_to_a_whole_community_on_an_exceptional_occasion_does_not_establish_an_ordinary_individual_obligation_for_children:
  fixes communityCalled childOrdinarilyObliged :: "'s \<Rightarrow> bool"
    and crisis ordinary :: "'s"
  assumes "communityCalled crisis"
    "\<not> childOrdinarilyObliged ordinary"
    "crisis \<noteq> ordinary"
  shows "\<exists> a b. a \<noteq> b \<and> communityCalled a \<and> \<not> childOrdinarilyObliged b"
  using assms by blast

lemma necessity_and_a_conflict_with_a_more_urgent_duty_can_take_a_case_outside_literal_observance:
  fixes harmsEnd urgent cannotConsult exempt :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "harmsEnd occasion"
    "urgent occasion"
    "\<forall> a. urgent a \<longrightarrow> cannotConsult a"
    "\<forall> a. harmsEnd a \<longrightarrow> cannotConsult a \<longrightarrow> exempt a"
  shows "exempt occasion"
  by (rule urgent_exception_follows_the_purpose_of_the_common_rule[where emergency=occasion and literalHarms=harmsEnd and urgent=urgent and cannotConsult=cannotConsult and exemptLiteral=exempt]) (use assms in auto)+

lemma material_poverty_does_not_alone_decide_the_scope_of_the_historical_observance:
  fixes poor hasAccessWhenRequired :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "poor first \<and> hasAccessWhenRequired first"
    "poor second \<and> \<not> hasAccessWhenRequired second"
  shows "(\<exists> p. poor p \<and> hasAccessWhenRequired p) \<and> (\<exists> p. poor p \<and> \<not> hasAccessWhenRequired p)"
  using assms by blast

lemma the_three_readings_of_the_bridegroom_saying_do_not_all_exclude_every_spiritually_joyful_observance:
  fixes mournful joyous fittingForPerfect :: "'a \<Rightarrow> bool"
    and contemplative :: "'a"
  assumes "joyous contemplative \<and> fittingForPerfect contemplative"
    "\<forall> a. joyous a \<longrightarrow> \<not> mournful a"
  shows "\<exists> a. fittingForPerfect a \<and> \<not> mournful a"
  using assms by blast

end
