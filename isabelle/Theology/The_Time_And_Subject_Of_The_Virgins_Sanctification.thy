theory The_Time_And_Subject_Of_The_Virgins_Sanctification
  imports Lombard_Baptismal_Ministry_And_Confirmation_Arguments Aquinas_TertiaMotherAndAnnunciation
begin

lemma identifying_natural_birth_with_delivery_would_postpone_spiritual_birth_under_the_pauline_order:
  fixes prenatal :: "'s"
    and sanctified spirituallyBorn naturallyBorn :: "'s \<Rightarrow> bool"
  assumes "\<not> naturallyBorn prenatal"
    "\<forall> t. sanctified t \<longrightarrow> spirituallyBorn t"
    "\<forall> t. spirituallyBorn t \<longrightarrow> naturallyBorn t"
  shows "\<not> sanctified prenatal"
  using assms by blast

lemma the_natural_can_precede_sanctifying_grace_even_when_that_grace_precedes_delivery:
  fixes conception grace birth :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before conception grace"
    "before grace birth"
    "\<forall> a b. before a b \<longrightarrow> \<not> before b a"
  shows "(before conception grace \<and> before grace birth) \<and> \<not> before birth grace"
  using assms by blast

lemma the_argument_from_rebirth_depends_on_taking_prior_delivery_as_necessary_for_every_mode_of_sanctification:
  fixes mary :: "'p"
    and sanctified reborn born :: "'p \<Rightarrow> bool"
  assumes "\<not> born mary"
    "\<forall> p. sanctified p \<longrightarrow> reborn p"
    "\<forall> p. reborn p \<longrightarrow> born p"
  shows "\<not> sanctified mary"
  using assms by blast

lemma grace_outside_the_ordinary_sacramental_order_is_compatible_with_prior_birth_as_a_condition_of_baptism:
  fixes recipient :: "'p"
    and born baptized sanctified :: "'p \<Rightarrow> bool"
  assumes "\<not> born recipient"
    "sanctified recipient"
    "\<forall> p. baptized p \<longrightarrow> born p"
  shows "(sanctified recipient \<and> \<not> baptized recipient) \<and> \<not> (\<forall> p. sanctified p \<longrightarrow> baptized p)"
proof -
  note distinction = exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism[where prophet=recipient and born=born and baptized=baptized and sanctified=sanctified, OF assms(1,2,3)]
  from distinction show ?thesis by blast
qed

lemma a_closed_gate_opposes_prenatal_cleansing_only_if_removing_personal_stain_already_opens_it:
  fixes mary :: "'p"
    and holy clean couldEnterIfDead :: "'p \<Rightarrow> bool"
  assumes "\<not> couldEnterIfDead mary"
    "\<forall> p. holy p \<longrightarrow> clean p"
    "\<forall> p. clean p \<longrightarrow> couldEnterIfDead p"
  shows "\<not> holy mary"
  using assms by blast

lemma a_remitted_personal_stain_and_an_awaited_opening_for_the_whole_nature_have_different_conditions:
  fixes mary patriarch :: "'p"
    and cleansed beforeSacrifice canEnter :: "'p \<Rightarrow> bool"
  assumes "cleansed mary \<and> cleansed patriarch"
    "beforeSacrifice mary \<and> beforeSacrifice patriarch"
    "\<forall> p. beforeSacrifice p \<longrightarrow> \<not> canEnter p"
  shows "(cleansed mary \<and> \<not> canEnter mary) \<and> (cleansed patriarch \<and> \<not> canEnter patriarch) \<and> \<not> (\<forall> p. cleansed p \<longrightarrow> canEnter p)"
  using assms by blast

lemma the_analogy_with_an_ongoing_actual_sin_requires_the_origin_to_continue_for_the_whole_time_in_the_womb:
  fixes prenatal :: "'t"
    and inWomb receivingNature canCleanse :: "'t \<Rightarrow> bool"
  assumes "inWomb prenatal"
    "\<forall> t. inWomb t \<longrightarrow> receivingNature t"
    "\<forall> t. receivingNature t \<longrightarrow> \<not> canCleanse t"
  shows "\<not> canCleanse prenatal"
  using assms by blast

lemma continued_growth_after_animation_does_not_prolong_the_initial_reception_of_nature_on_the_medieval_account:
  fixes later :: "'t"
    and inWomb hasNature receivingNature :: "'t \<Rightarrow> bool"
  assumes "inWomb later \<and> hasNature later"
    "\<forall> t. hasNature t \<longrightarrow> \<not> receivingNature t"
  shows "(inWomb later \<and> \<not> receivingNature later) \<and> \<not> (\<forall> t. inWomb t \<longrightarrow> receivingNature t)"
  using assms by blast

lemma the_nativity_feast_supports_holiness_at_birth_given_the_liturgical_rule_and_the_stage_at_which_its_subject_is_celebrated:
  fixes mary :: "'p"
    and natalFeast holyAtBirth hallowedInWomb :: "'p \<Rightarrow> bool"
  assumes "natalFeast mary"
    "\<forall> p. natalFeast p \<longrightarrow> holyAtBirth p"
    "\<forall> p. holyAtBirth p \<longrightarrow> hallowedInWomb p"
  shows "holyAtBirth mary \<and> hallowedInWomb mary"
  using assms by blast

lemma the_priority_of_marys_privilege_would_extend_to_preanimation_grace_if_the_prophetic_examples_established_it:
  fixes mary prophet :: "'p"
    and standsAbove :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and beforeAnimation :: "'p \<Rightarrow> bool"
  assumes "standsAbove mary prophet"
    "beforeAnimation prophet"
    "\<forall> p q. standsAbove p q \<longrightarrow> beforeAnimation q \<longrightarrow> beforeAnimation p"
  shows "beforeAnimation mary"
  using assms by blast

lemma jeremiahs_predestination_precedes_formation_while_the_sanctification_promised_to_him_precedes_birth:
  fixes foreknowledge formation grace birth :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before foreknowledge formation \<and> before grace birth"
    "before formation grace"
    "\<forall> a b. before a b \<longrightarrow> \<not> before b a"
  shows "(before foreknowledge formation \<and> before grace birth) \<and> \<not> before grace formation"
  using assms by blast

lemma the_anselmian_maximum_of_purity_supports_the_objection_only_if_never_contracting_the_stain_is_an_admissible_greater_purity:
  fixes mary :: "'c"
    and contracts admissible :: "'c \<Rightarrow> bool"
    and purer :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> c. admissible c \<longrightarrow> \<not> purer c mary"
    "contracts mary \<longrightarrow> (\<exists> c. admissible c \<and> purer c mary)"
  shows "\<not> contracts mary"
  using assms by blast

lemma aquinas_requires_a_redeemed_marys_prior_contraction_while_allowing_her_to_be_clean_at_birth:
  fixes mary christ :: "'p"
    and redeemed onceContracted cleanAtBirth :: "'p \<Rightarrow> bool"
  assumes "redeemed mary"
    "\<forall> p. redeemed p \<longrightarrow> onceContracted p"
    "cleanAtBirth mary"
    "\<not> onceContracted christ \<and> cleanAtBirth christ"
  shows "(onceContracted mary \<and> cleanAtBirth mary) \<and> (\<not> onceContracted christ \<and> cleanAtBirth christ) \<and> \<not> (\<forall> p. cleanAtBirth p \<longrightarrow> \<not> onceContracted p)"
  using assms by blast

lemma the_conception_feast_would_establish_holiness_at_conception_if_its_date_were_identical_with_the_event_of_sanctification:
  fixes conception :: "'d"
    and observed sanctifiedThen beforeAnimation :: "'d \<Rightarrow> bool"
  assumes "observed conception"
    "\<forall> d. observed d \<longrightarrow> sanctifiedThen d"
    "beforeAnimation conception"
  shows "\<exists> d. beforeAnimation d \<and> sanctifiedThen d"
  using assms by blast

lemma a_calendar_date_chosen_for_an_undated_sanctification_does_not_locate_the_gift_on_that_date:
  fixes first other :: "'c"
    and festival :: "'d"
    and commemorates grant :: "'c \<Rightarrow> 'd"
  assumes "commemorates first = festival \<and> commemorates other = festival"
    "grant first = festival \<and> grant other \<noteq> festival"
  shows "commemorates first = commemorates other \<and> grant first \<noteq> grant other \<and> \<not> (\<forall> c. grant c = commemorates c)"
  using assms by metis

lemma the_olive_tree_argument_transmits_parental_sanctity_only_if_the_figurative_rule_applies_to_bodily_generation:
  fixes parent child :: "'p"
    and rootOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and holy :: "'p \<Rightarrow> bool"
  assumes "rootOf parent child"
    "holy parent"
    "\<forall> p q. rootOf p q \<longrightarrow> holy p \<longrightarrow> holy q"
  shows "holy child"
  using assms by blast

lemma the_personal_reception_of_grace_by_parents_does_not_transfer_all_the_effects_of_the_future_resurrection_to_their_children:
  fixes parent child :: "'p"
    and parentOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and personallyClean inheritsStain :: "'p \<Rightarrow> bool"
  assumes "parentOf parent child"
    "personallyClean parent"
    "inheritsStain child"
  shows "(personallyClean parent \<and> inheritsStain child) \<and> \<not> (\<forall> p q. parentOf p q \<longrightarrow> personallyClean p \<longrightarrow> \<not> inheritsStain q)"
  using assms by blast

lemma the_completed_tabernacle_precedes_the_glory_on_the_typological_reading_of_exodus:
  fixes completion glory bodyAndSoul grace :: "'t"
    and figure :: "'t \<Rightarrow> 't"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before completion glory"
    "figure completion = bodyAndSoul \<and> figure glory = grace"
    "\<forall> a b. before a b \<longrightarrow> before (figure a) (figure b)"
  shows "before bodyAndSoul grace"
  using assms by metis

end
