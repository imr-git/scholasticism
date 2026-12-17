theory The_Liberty_Of_Grace_And_The_Right_Of_The_Preacher
  imports A_Delegated_Ministry_Business_For_A_Neighbor_And_Work_For_Support_Disputed Moral_Gospel_Precepts What_The_Seed_Contains_And_How_Love_Bears_The_Yoke
begin

lemma identifying_the_kingdom_with_inward_justice_excludes_outward_obligations_only_if_only_its_constituents_can_be_commanded:
  fixes meals :: "'a"
    and outward constitutive commanded :: "'a \<Rightarrow> bool"
  assumes "outward meals"
    "\<forall> a. outward a \<longrightarrow> \<not> constitutive a"
    "\<forall> a. commanded a \<longrightarrow> constitutive a"
  shows "\<not> commanded meals"
  using assms by blast

lemma an_external_deed_that_undoes_peace_and_a_choice_of_food_that_does_not_can_have_different_relations_to_the_kingdom:
  fixes strife meal :: "'a"
    and destroysPeace opposedToKingdom :: "'a \<Rightarrow> bool"
  assumes "destroysPeace strife"
    "\<forall> a. destroysPeace a \<longrightarrow> opposedToKingdom a"
    "\<not> opposedToKingdom meal"
  shows "opposedToKingdom strife \<and> strife \<noteq> meal"
  using assms by metis

lemma freedom_in_second_corinthians_excludes_every_external_duty_only_under_a_definition_of_duty_as_external_compulsion:
  fixes believer :: "'p"
    and hasSpirit freeFromCompulsion hasDuty :: "'p \<Rightarrow> bool"
  assumes "hasSpirit believer"
    "\<forall> p. hasSpirit p \<longrightarrow> freeFromCompulsion p"
    "\<forall> p. hasDuty p \<longrightarrow> \<not> freeFromCompulsion p"
  shows "\<not> hasDuty believer"
  using assms by blast

lemma an_obligatory_act_can_be_freely_done_when_a_fitting_interior_habit_is_its_principle:
  fixes action choice :: "'a"
    and required fittingHabit fromWithin freeAct indifferent :: "'a \<Rightarrow> bool"
  assumes "required action"
    "fittingHabit action"
    "\<forall> a. fittingHabit a \<longrightarrow> fromWithin a"
    "\<forall> a. fromWithin a \<longrightarrow> freeAct a"
    "indifferent choice"
    "\<forall> a. indifferent a \<longrightarrow> \<not> required a"
  shows "(required action \<and> freeAct action) \<and> \<not> required choice \<and> \<not> (\<forall> a. required a \<longrightarrow> \<not> freeAct a)"
  using assms by blast

lemma the_hand_and_heart_contrast_excludes_joint_governance_only_if_the_two_scopes_are_mutually_exclusive:
  fixes gospel :: "'l"
    and ordersMind ordersHand :: "'l \<Rightarrow> bool"
  assumes "ordersMind gospel"
    "\<forall> l. ordersMind l \<longrightarrow> \<not> ordersHand l"
  shows "\<not> ordersHand gospel"
  using assms by blast

lemma restraining_an_inordinate_inward_source_can_restrain_the_outward_act_that_depends_on_it:
  fixes disciple :: "'p"
    and assentsOutOfOrder doesDeed :: "'p \<Rightarrow> bool"
  assumes "\<not> assentsOutOfOrder disciple"
    "\<forall> p. doesDeed p \<longrightarrow> assentsOutOfOrder p"
  shows "\<not> doesDeed disciple"
  using assms by blast

lemma belief_in_the_light_entails_a_duty_about_deeds_if_those_called_children_of_light_must_walk_accordingly:
  fixes believer :: "'p"
    and trustsLight childOfLight owesDeeds rejectsDarkness :: "'p \<Rightarrow> bool"
  assumes "trustsLight believer"
    "\<forall> p. trustsLight p \<longrightarrow> childOfLight p"
    "\<forall> p. childOfLight p \<longrightarrow> owesDeeds p \<and> rejectsDarkness p"
  shows "childOfLight believer \<and> owesDeeds believer \<and> rejectsDarkness believer"
  using assms by blast

lemma public_confession_and_denial_have_opposed_relations_to_faith_while_a_contingent_external_choice_can_be_left_for_determination:
  fixes confession denial custom :: "'a"
    and accords contradicts commanded forbidden fixed necessary discretionary :: "'a \<Rightarrow> bool"
  assumes "accords confession \<and> contradicts denial"
    "\<forall> a. accords a \<longrightarrow> commanded a"
    "\<forall> a. contradicts a \<longrightarrow> forbidden a"
    "\<not> necessary custom"
    "\<forall> a. fixed a \<longrightarrow> necessary a"
    "\<forall> a. \<not> fixed a \<longrightarrow> discretionary a"
  shows "(commanded confession \<and> forbidden denial) \<and> discretionary custom"
proof -
  note choice = some_outward_determinations_are_left_to_human_judgment[where fixedByGospel=fixed and necessaryToGrace=necessary and openForDecision=discretionary and practice=custom, OF assms(4-6)]
  from choice assms(1-3) show ?thesis by blast
qed

lemma new_explicit_teaching_about_the_trinity_demands_new_outward_moral_norms_only_if_every_new_article_requires_a_new_moral_deed:
  fixes trinity :: "'d"
    and newlyExplicit :: "'d \<Rightarrow> bool"
    and newMoralRule :: "'a \<Rightarrow> bool"
    and corresponds :: "'a \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "newlyExplicit trinity"
    "\<forall> d. newlyExplicit d \<longrightarrow> (\<exists> a. newMoralRule a \<and> corresponds a d)"
  shows "\<exists> a. newMoralRule a \<and> corresponds a trinity"
  using assms by blast

lemma an_article_beyond_natural_reason_and_an_act_governed_by_practical_reason_have_distinct_conditions_of_disclosure:
  fixes trinity justice :: "'i"
    and exceedsReason naturalRule :: "'i \<Rightarrow> bool"
  assumes "exceedsReason trinity"
    "naturalRule justice"
    "\<forall> i. exceedsReason i \<longrightarrow> \<not> naturalRule i"
  shows "\<not> naturalRule trinity \<and> trinity \<noteq> justice"
  using assms by metis

lemma the_presence_of_sacraments_and_absence_of_a_dominical_rite_for_each_sacred_object_would_be_a_defect_only_under_a_uniform_institution_rule:
  fixes altar :: "'r"
    and sacred dominicallyDetermined :: "'r \<Rightarrow> bool"
    and completeOrder :: "bool"
  assumes "sacred altar"
    "\<not> dominicallyDetermined altar"
    "completeOrder \<longrightarrow> (\<forall> r. sacred r \<longrightarrow> dominicallyDetermined r)"
  shows "\<not> completeOrder"
  using assms by blast

lemma an_altar_consecration_can_be_sacred_without_conferring_the_grace_that_requires_a_sacraments_institution_by_christ:
  fixes baptism altar :: "'r"
    and confers requiresChrist establishedByFaithful :: "'r \<Rightarrow> bool"
  assumes "confers baptism"
    "\<forall> r. confers r \<longrightarrow> requiresChrist r"
    "establishedByFaithful altar \<and> \<not> confers altar"
  shows "requiresChrist baptism \<and> (establishedByFaithful altar \<and> \<not> confers altar) \<and> baptism \<noteq> altar"
  using assms by metis

lemma a_rule_for_apostles_on_a_mission_entails_a_corresponding_rule_for_every_hearer_only_under_a_parity_of_offices:
  fixes apostle hearer :: "'p"
    and sent hearerOfGospel subjectToObservance :: "'p \<Rightarrow> bool"
  assumes "sent apostle \<and> subjectToObservance apostle"
    "hearerOfGospel hearer"
    "\<forall> p q. sent p \<longrightarrow> subjectToObservance p \<longrightarrow> hearerOfGospel q \<longrightarrow> subjectToObservance q"
  shows "subjectToObservance hearer"
  using assms by blast

lemma pauls_waiver_of_his_right_to_support_explains_why_the_mission_instruction_need_not_command_every_preacher_to_take_maintenance:
  fixes occasion :: "'a"
    and works hasRight waives avoidsBurden takesMaintenance :: "'a \<Rightarrow> bool"
  assumes "works occasion"
    "hasRight occasion \<and> waives occasion"
    "\<forall> a. hasRight a \<longrightarrow> waives a \<longrightarrow> avoidsBurden a"
    "\<forall> a. waives a \<longrightarrow> \<not> takesMaintenance a"
  shows "(hasRight occasion \<and> avoidsBurden occasion \<and> \<not> takesMaintenance occasion) \<and> \<not> (\<forall> a. hasRight a \<longrightarrow> takesMaintenance a)"
proof -
  note ministry = pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received[where works=works and hasRight=hasRight and waives=waives and avoidsBurden=avoidsBurden and occasion=occasion, OF assms(1-3)]
  from ministry assms(2,4) show ?thesis by blast
qed

lemma the_lack_of_a_new_positive_judicial_code_is_a_defect_only_if_sufficiency_requires_such_a_code:
  fixes gospel :: "'l"
    and hasNewCode sufficient :: "'l \<Rightarrow> bool"
  assumes "\<not> hasNewCode gospel"
    "\<forall> l. sufficient l \<longrightarrow> hasNewCode l"
  shows "\<not> sufficient gospel"
  using assms by blast

lemma different_positive_determinations_can_preserve_the_same_general_claim_of_justice_and_leave_a_decision_to_the_office_charged_with_it:
  fixes first second :: "'r"
    and commonJustice :: "'s"
    and standard :: "'r \<Rightarrow> 's"
    and assignedToRuler :: "'r \<Rightarrow> bool"
  assumes "standard first = commonJustice \<and> standard second = commonJustice"
    "first \<noteq> second"
    "assignedToRuler first \<and> assignedToRuler second"
  shows "(standard first = standard second \<and> assignedToRuler first \<and> assignedToRuler second) \<and> \<not> (\<forall> x y. standard x = standard y \<longrightarrow> x = y)"
  using assms by metis

lemma the_wise_builders_omission_of_no_essential_element_connects_matthews_rock_to_the_sufficiency_of_practical_teaching:
  fixes necessary supplied :: "'r \<Rightarrow> bool"
    and builderWise :: "bool"
  assumes "builderWise"
    "builderWise \<longrightarrow> (\<forall> r. necessary r \<longrightarrow> supplied r)"
  shows "\<not> (\<exists> r. necessary r \<and> \<not> supplied r)"
  using assms by blast

lemma baptism_as_entry_and_a_moral_act_required_by_charity_fall_within_institution_while_a_local_custom_may_lack_that_necessity:
  fixes baptism act custom :: "'a"
    and introduces required determined :: "'a \<Rightarrow> bool"
  assumes "introduces baptism"
    "required act"
    "\<forall> a. introduces a \<or> required a \<longrightarrow> determined a"
    "\<not> determined custom"
  shows "(determined baptism \<and> determined act) \<and> \<not> (introduces custom \<or> required custom)"
proof -
  note two = exterior_commands_are_explained_by_entry_into_and_use_of_grace[where introducesGrace=introduces and requiredByVirtue=required and determined=determined and sacrament=baptism and moralAct=act, OF assms(1-3)]
  from two assms(3,4) show ?thesis by blast
qed

end
