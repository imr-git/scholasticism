theory Two_Orders_Of_Remedy_And_The_Institution_Of_Penance
  imports Lombard_Repentance_And_Undivided_Conversion_Arguments The_Gesture_Of_Fullness_And_The_Need_For_A_Remedy
begin

lemma an_exclusive_use_of_the_plank_image_for_hiding_faults_would_exclude_confession_from_its_scope:
  fixes confession :: "'c"
    and discloses hides plank :: "'c \<Rightarrow> bool"
  assumes "discloses confession"
    "\<forall> c. discloses c \<longrightarrow> \<not> hides c"
    "\<forall> c. plank c \<longrightarrow> hides c"
  shows "\<not> plank confession"
  using assms by blast

lemma the_avoidance_of_added_scandal_and_the_acknowledgment_of_a_past_fault_have_different_moral_objects:
  fixes unpublicized refusal :: "'c"
    and addsScandal remainsGuilty withholdsConfession repents :: "'c \<Rightarrow> bool"
  assumes "\<not> addsScandal unpublicized \<and> remainsGuilty unpublicized"
    "withholdsConfession refusal"
    "\<forall> c. repents c \<longrightarrow> \<not> withholdsConfession c"
  shows "\<not> (\<forall> c. \<not> addsScandal c \<longrightarrow> \<not> remainsGuilty c) \<and> \<not> repents refusal"
  using assms by blast

lemma a_single_order_for_every_kind_of_foundation_would_put_each_penitential_act_before_baptism:
  fixes penance :: "'r"
    and foundation priorInDoctrine priorToBaptism :: "'r \<Rightarrow> bool"
  assumes "foundation penance"
    "\<forall> r. foundation r \<longrightarrow> priorInDoctrine r"
    "\<forall> r. priorInDoctrine r \<longrightarrow> priorToBaptism r"
  shows "priorToBaptism penance"
  using assms by blast

lemma being_first_in_rebuilding_and_being_a_disposition_before_baptism_assign_different_kinds_of_priority:
  fixes rebuilding preparation :: "'a"
    and firstInRecovery priorToBaptism postbaptismal :: "'a \<Rightarrow> bool"
  assumes "firstInRecovery rebuilding \<and> postbaptismal rebuilding"
    "priorToBaptism preparation"
    "\<forall> a. postbaptismal a \<longrightarrow> \<not> priorToBaptism a"
  shows "(firstInRecovery rebuilding \<and> \<not> priorToBaptism rebuilding) \<and> \<not> postbaptismal preparation"
  using assms by blast

lemma the_fourth_rite_in_a_numbered_list_cannot_be_second_in_that_same_numbering:
  fixes penance :: "'r"
    and rank :: "'r \<Rightarrow> nat"
  assumes "rank penance = 4"
  shows "rank penance \<noteq> 2"
  using assms by simp

lemma fourth_in_the_list_of_rites_and_second_in_the_order_of_remedies_use_different_orderings:
  fixes penance :: "'r"
    and rankInList orderOfRemedy :: "'r \<Rightarrow> nat"
  assumes "rankInList penance = 4"
    "orderOfRemedy penance = 2"
  shows "rankInList penance \<noteq> orderOfRemedy penance \<and> \<not> (\<forall> r. rankInList r = orderOfRemedy r)"
proof -
  have d: "rankInList penance \<noteq> orderOfRemedy penance" using assms by simp
  from d show ?thesis by blast
qed

lemma jeromes_image_distinguishes_the_person_whose_integrity_has_continued_from_the_person_who_recovers_what_was_lost:
  fixes first wreck now :: "'t"
    and kept regained :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. kept t"
    "regained first"
    "\<not> regained wreck"
    "regained now"
  shows "(kept now \<and> regained now) \<and> (\<exists> t. kept t \<and> \<not> regained t) \<and> \<not> (\<forall> t. kept t \<longleftrightarrow> regained t)"
proof -
  note witness = jeromes_intact_ship_and_the_second_resource_after_loss_explain_two_different_histories_of_possession[where initial=first and middle=wreck and now=now and kept=kept and restored=regained, OF assms(1-4)]
  from witness show ?thesis by blast
qed

lemma generation_growth_and_nourishment_belong_to_integrity_while_medicine_presupposes_a_contingent_loss:
  fixes intact :: "'p"
    and generation growth food fallen restoration :: "'p \<Rightarrow> bool"
  assumes "generation intact"
    "\<not> fallen intact"
    "\<forall> p. restoration p \<longrightarrow> fallen p"
    "growth intact \<and> food intact"
  shows "((generation intact \<and> \<not> restoration intact) \<and> growth intact \<and> food intact) \<and> \<not> (\<forall> p. generation p \<longrightarrow> restoration p)"
proof -
  have h: "generation intact \<and> \<not> restoration intact" by (rule spiritual_generation_and_a_remedy_after_a_fall_have_different_conditions_of_need[where intact=intact and needsGeneration=generation and hasFallen=fallen and needsRestoration=restoration, OF assms(1-3)])
  from h assms(4) show ?thesis by blast
qed

lemma assuming_that_a_natural_duty_cannot_receive_further_determination_would_exclude_the_institution_of_penitential_actions:
  fixes repentance :: "'a"
    and naturalDuty institution :: "'a \<Rightarrow> bool"
  assumes "naturalDuty repentance"
    "\<forall> a. naturalDuty a \<longrightarrow> \<not> institution a"
  shows "\<not> institution repentance"
  using assms by blast

lemma the_ninevites_hope_of_divine_pardon_adds_an_object_of_faith_to_the_natural_recognition_of_wrong:
  fixes ninevite :: "'p"
    and recognizesWrong hearsJonah hopesForMercy showsSorrow :: "'p \<Rightarrow> bool"
  assumes "recognizesWrong ninevite"
    "hearsJonah ninevite"
    "\<forall> p. recognizesWrong p \<longrightarrow> showsSorrow p"
    "\<forall> p. hearsJonah p \<longrightarrow> recognizesWrong p \<longrightarrow> hopesForMercy p"
  shows "showsSorrow ninevite \<and> hopesForMercy ninevite"
  using assms by blast

lemma jeremiahs_reproach_would_rule_out_a_new_institution_only_if_penitence_under_both_laws_were_identical_in_every_prescription:
  fixes repentance :: "'r"
    and commandedBefore canBeNewlyDetermined :: "'r \<Rightarrow> bool"
  assumes "commandedBefore repentance"
    "\<forall> r. commandedBefore r \<longrightarrow> \<not> canBeNewlyDetermined r"
  shows "\<not> canBeNewlyDetermined repentance"
  using assms by blast

lemma the_levitical_offering_can_acknowledge_fault_to_a_priest_before_the_institution_of_the_keys:
  fixes offering :: "'c"
    and broughtForOffense acknowledgesFault underKeys :: "'c \<Rightarrow> bool"
  assumes "broughtForOffense offering"
    "\<forall> c. broughtForOffense c \<longrightarrow> acknowledgesFault c"
    "\<not> underKeys offering"
  shows "acknowledgesFault offering \<and> \<not> (\<forall> c. acknowledgesFault c \<longrightarrow> underKeys c)"
  using assms by blast

lemma a_public_summons_to_repent_that_preceded_all_instruction_on_baptism_would_reverse_the_proposed_order_on_that_dating:
  fixes baptismTeaching callToRepent :: "nat"
  assumes "callToRepent < baptismTeaching"
  shows "\<not> baptismTeaching < callToRepent"
  using assms by arith

lemma johns_imprisonment_places_the_conversation_with_nicodemus_before_the_matthaean_summons:
  fixes nicodemus prison summons :: "nat"
  assumes "nicodemus < prison"
    "prison < summons"
  shows "nicodemus < summons \<and> \<not> summons < nicodemus"
  using assms by arith

lemma treating_personal_use_as_a_condition_for_institution_would_preclude_christs_institution_of_penance:
  fixes penance :: "'r"
    and institutedByChrist usedByChrist :: "'r \<Rightarrow> bool"
  assumes "\<not> usedByChrist penance"
    "\<forall> r. institutedByChrist r \<longrightarrow> usedByChrist r"
  shows "\<not> institutedByChrist penance"
  using assms by blast

lemma christ_can_give_the_effect_of_penance_without_needing_to_receive_the_rite_as_a_penitent:
  fixes christ :: "'a"
    and sinned needsPenance givesPardon institutes :: "'a \<Rightarrow> bool"
  assumes "\<not> sinned christ"
    "\<forall> a. needsPenance a \<longrightarrow> sinned a"
    "institutes christ"
    "\<forall> a. institutes a \<longrightarrow> givesPardon a"
  shows "(givesPardon christ \<and> \<not> needsPenance christ) \<and> \<not> (\<forall> a. institutes a \<longrightarrow> needsPenance a)"
  using assms by blast

lemma lukes_commission_joins_penitence_and_remission_in_christs_name_to_preaching_among_all_peoples:
  fixes people :: "'n"
    and addressed preachRepentance preachPardon :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. addressed n"
    "\<forall> n. addressed n \<longrightarrow> preachRepentance n \<and> preachPardon n"
  shows "preachRepentance people \<and> preachPardon people"
  using assms by blast

lemma antecedent_natural_reason_for_repentance_is_compatible_with_christ_determining_its_acts_ministry_and_source_of_efficacy:
  fixes prior present :: "'a"
    and natural prescribed keys efficacy :: "'a \<Rightarrow> bool"
  assumes "natural prior"
    "\<not> prescribed prior"
    "prescribed present"
    "keys present"
    "efficacy present"
  shows "\<not> (\<forall> a. natural a \<longrightarrow> prescribed a) \<and> (prescribed present \<and> keys present \<and> efficacy present)"
proof -
  have h: "\<not> (\<forall>a. natural a \<longrightarrow> prescribed a)" by (rule natural_repentance_can_precede_the_institution_of_its_sacramental_form[where earlierAct=prior and naturalRepentance=natural and prescribedSacramentalForm=prescribed, OF assms(1,2)])
  from h assms(3-5) show ?thesis by blast
qed

end
