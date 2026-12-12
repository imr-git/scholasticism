theory The_Recipient_The_Sanctifier_And_The_Different_Rites
  imports Preparation_Remission_And_The_Duration_Of_Johns_Ministry
begin

lemma the_innocence_of_christ_excludes_his_baptism_only_if_every_person_receiving_a_washing_requires_purification:
  fixes christ :: "'p"
    and receives needsCleansing :: "'p \<Rightarrow> bool"
  assumes "\<not> needsCleansing christ"
    "\<forall> p. receives p \<longrightarrow> needsCleansing p"
  shows "\<not> receives christ"
  using assms by blast

lemma the_person_who_outwardly_receives_the_washing_can_be_the_agent_of_sanctification_for_others:
  fixes john christ other :: "'p"
    and washes sanctifies :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and personallyNeedsRemission :: "'p \<Rightarrow> bool"
  assumes "washes john christ"
    "sanctifies christ other"
    "\<not> personallyNeedsRemission christ"
  shows "(washes john christ \<and> sanctifies christ other) \<and> \<not> (\<forall> p q. washes p q \<longrightarrow> personallyNeedsRemission q)"
  using assms by blast

lemma the_absence_of_an_old_law_command_rules_out_christs_baptism_only_if_fulfilling_an_old_command_is_the_only_reason_for_his_rites:
  fixes baptism :: "'r"
    and commandedByOldLaw fittingForChrist :: "'r \<Rightarrow> bool"
  assumes "\<not> commandedByOldLaw baptism"
    "\<forall> r. fittingForChrist r \<longrightarrow> commandedByOldLaw r"
  shows "\<not> fittingForChrist baptism"
  using assms by blast

lemma fulfilling_the_old_law_and_inaugurating_the_new_give_different_grounds_for_two_rites_undertaken_by_the_same_person:
  fixes circumcision baptism :: "'r"
    and fulfillsOld beginsNew fitting :: "'r \<Rightarrow> bool"
  assumes "fulfillsOld circumcision"
    "beginsNew baptism"
    "\<forall> r. fulfillsOld r \<or> beginsNew r \<longrightarrow> fitting r"
    "\<not> fulfillsOld baptism"
  shows "(fitting circumcision \<and> fitting baptism) \<and> \<not> (\<forall> r. fitting r \<longrightarrow> fulfillsOld r)"
  using assms by blast

lemma a_first_mover_principle_excludes_christs_reception_only_under_the_same_kind_of_motion_in_which_he_is_first:
  fixes spiritual water :: "'k"
    and first receives :: "'k \<Rightarrow> bool"
  assumes "first spiritual"
    "\<forall> k. first k \<longrightarrow> \<not> receives k"
    "water = spiritual"
  shows "\<not> receives water"
  using assms by auto

lemma being_first_in_spiritual_baptism_is_consistent_with_receiving_a_washing_in_water:
  fixes spiritual water :: "'k"
    and first receives :: "'k \<Rightarrow> bool"
  assumes "first spiritual"
    "\<forall> k. first k \<longrightarrow> \<not> receives k"
    "receives water"
  shows "(\<not> receives spiritual \<and> receives water) \<and> spiritual \<noteq> water"
  using assms by auto

lemma matthew_assigns_to_jesuss_journey_from_galilee_the_purpose_of_receiving_baptism_from_john:
  fixes jesus john :: "'p"
    and jordan :: "'l"
    and goesTo :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and seeksWashingBy :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "goesTo jesus jordan"
    "seeksWashingBy jesus john"
  shows "\<exists> p. goesTo p jordan \<and> seeksWashingBy p john"
  using assms by blast

lemma the_name_baptism_of_repentance_excludes_an_innocent_recipient_only_if_actual_penitence_is_required_of_every_recipient:
  fixes christ :: "'p"
    and receives repents hasSinned :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> repents p"
    "\<forall> p. repents p \<longrightarrow> hasSinned p"
    "\<not> hasSinned christ"
  shows "\<not> receives christ"
  using assms by blast

lemma receiving_a_rite_one_does_not_need_can_serve_as_an_example_to_someone_who_does_need_their_own_saving_rite:
  fixes christ disciple :: "'p"
    and receives needs setsExample exhorted :: "'p \<Rightarrow> bool"
  assumes "receives christ"
    "\<not> needs christ"
    "\<forall> p. receives p \<longrightarrow> setsExample p"
    "needs disciple"
    "\<forall> p. setsExample christ \<longrightarrow> needs p \<longrightarrow> exhorted p"
  shows "(setsExample christ \<and> \<not> needs christ) \<and> exhorted disciple"
proof -
  have model: "setsExample christ \<and> \<not> needs christ" by (rule an_exemplary_action_can_be_undertaken_without_the_defect_it_cures_in_others[where christ=christ and receivesBaptism=receives and needsCleansing=needs and setsExample=setsExample, OF assms(1-3)])
  from model assms(4,5) show ?thesis by blast
qed

lemma excluding_both_extremes_would_exclude_an_intermediate_rite_only_if_accepting_the_middle_required_accepting_at_least_one_extreme:
  fixes legal john christian :: "'r"
    and received :: "'r \<Rightarrow> bool"
  assumes "\<not> received legal"
    "\<not> received christian"
    "received john \<longrightarrow> received legal \<or> received christian"
  shows "\<not> received john"
  using assms by blast

lemma an_intermediate_rite_can_have_a_property_missing_at_either_extreme_and_so_meet_a_different_condition_for_fitness:
  fixes legal john christian :: "'r"
    and merelyFigural confersGrace :: "'r \<Rightarrow> bool"
  assumes "merelyFigural legal"
    "\<not> merelyFigural john \<and> \<not> confersGrace john"
    "confersGrace christian"
  shows "(john \<noteq> legal \<and> john \<noteq> christian) \<and> (\<exists> r. \<not> merelyFigural r \<and> \<not> confersGrace r)"
  using assms by auto

lemma the_rule_assigning_every_greatest_thing_to_christ_would_exclude_a_nonmaximal_baptism_only_if_it_applied_to_remedies_received:
  fixes john :: "'r"
    and maximallyEffective fittingForChrist :: "'r \<Rightarrow> bool"
  assumes "\<not> maximallyEffective john"
    "\<forall> r. fittingForChrist r \<longrightarrow> maximallyEffective r"
  shows "\<not> fittingForChrist john"
  using assms by blast

lemma a_persons_perfection_can_remove_need_for_the_most_effective_remedy_without_diminishing_that_remedys_efficacy:
  fixes christ :: "'p"
    and remedy :: "'r"
    and healthy :: "'p \<Rightarrow> bool"
    and powerful :: "'r \<Rightarrow> bool"
    and needs :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "healthy christ"
    "powerful remedy"
    "\<forall> p r. healthy p \<longrightarrow> \<not> needs p r"
  shows "(powerful remedy \<and> \<not> needs christ remedy) \<and> \<not> (\<forall> r. powerful r \<longrightarrow> needs christ r)"
  using assms by blast

lemma matthews_named_minister_identifies_johns_washing_as_the_rite_jesus_sought:
  fixes christ john :: "'p"
    and johnsRite :: "'r"
    and seeksFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and offers :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and intendedRite :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "seeksFrom christ john"
    "offers john johnsRite"
    "\<forall> p m r. seeksFrom p m \<longrightarrow> offers m r \<longrightarrow> intendedRite p r"
  shows "intendedRite christ johnsRite"
  using assms by blast

lemma grace_from_the_first_personal_union_excludes_needing_a_spiritual_washing_to_acquire_grace_at_the_jordan:
  fixes first jordan :: "'t"
    and united full needsFirstGrace :: "'t \<Rightarrow> bool"
  assumes "united first"
    "\<forall> t. united t \<longrightarrow> full t"
    "full first \<longrightarrow> full jordan"
    "\<forall> t. full t \<longrightarrow> \<not> needsFirstGrace t"
  shows "(full first \<and> full jordan) \<and> \<not> needsFirstGrace jordan"
proof -
  have initial: "full first" by (rule personal_union_at_conception_places_the_fullness_of_grace_there[where firstInstant=first and unitedToWord=united and graceFromUnion=full, OF assms(1,2)])
  from initial assms(3,4) show ?thesis by blast
qed

end
