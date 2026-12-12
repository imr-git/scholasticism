theory The_Gesture_Of_Fullness_And_The_Need_For_A_Remedy
  imports The_Form_Of_Absolution_And_The_Authority_Of_The_Keys
begin

lemma extending_the_gesture_of_healing_in_mark_to_every_kind_of_sickness_would_include_the_spiritually_sick:
  fixes penitent :: "'p"
    and spiritualIllness sickInBroadSense needsHands :: "'p \<Rightarrow> bool"
  assumes "spiritualIllness penitent"
    "\<forall> p. spiritualIllness p \<longrightarrow> sickInBroadSense p"
    "\<forall> p. sickInBroadSense p \<longrightarrow> needsHands p"
  shows "needsHands penitent"
  using assms by blast

lemma a_touch_that_heals_bodily_illness_serves_as_a_miraculous_sign_without_imposing_that_gesture_as_a_condition_of_every_sacrament:
  fixes contact :: "'e"
    and bodilyHealing miraculous sacramental imposition :: "'e \<Rightarrow> bool"
  assumes "bodilyHealing contact \<and> imposition contact"
    "\<forall> e. bodilyHealing e \<longrightarrow> miraculous e"
    "\<not> sacramental contact"
  shows "(miraculous contact \<and> imposition contact) \<and> \<not> (\<forall> e. imposition e \<longrightarrow> sacramental e)"
  using assms by blast

lemma making_the_gesture_at_the_samaritan_reception_of_the_spirit_universal_would_apply_it_to_recovery_of_the_spirit_by_penance:
  fixes penance :: "'r"
    and restored receivesSpirit requiresHands :: "'r \<Rightarrow> bool"
  assumes "restored penance"
    "\<forall> r. restored r \<longrightarrow> receivesSpirit r"
    "\<forall> r. receivesSpirit r \<longrightarrow> requiresHands r"
  shows "requiresHands penance"
  using assms by blast

lemma baptism_is_a_counterexample_to_the_claim_that_every_reception_of_the_spirit_requires_imposition_of_hands:
  fixes baptism confirmation :: "'r"
    and receivesSpirit fullness requiresHands :: "'r \<Rightarrow> bool"
  assumes "receivesSpirit baptism \<and> \<not> requiresHands baptism"
    "fullness confirmation"
    "\<forall> r. fullness r \<longrightarrow> requiresHands r"
  shows "requiresHands confirmation \<and> \<not> (\<forall> r. receivesSpirit r \<longrightarrow> requiresHands r)"
  using assms by blast

lemma the_analogy_with_baptism_would_require_a_gesture_if_every_sacramental_form_required_the_minister_to_apply_material:
  fixes penance :: "'r"
    and spokenForm externalAct hands :: "'r \<Rightarrow> bool"
  assumes "spokenForm penance"
    "\<forall> r. spokenForm r \<longrightarrow> externalAct r"
    "externalAct penance \<longrightarrow> hands penance"
  shows "hands penance"
  using assms by blast

lemma requiring_an_external_application_from_the_minister_overlooks_the_penitents_own_acts_as_matter:
  fixes penance baptism :: "'r"
    and ministerApplies materialFromPenitent completedByWord :: "'r \<Rightarrow> bool"
  assumes "ministerApplies baptism"
    "materialFromPenitent penance"
    "\<forall> r. materialFromPenitent r \<longrightarrow> completedByWord r"
    "\<not> ministerApplies penance"
  shows "(ministerApplies baptism \<and> completedByWord penance) \<and> \<not> (\<forall> r. completedByWord r \<longrightarrow> ministerApplies r)"
  using assms by blast

lemma neither_of_the_two_gospel_commissions_about_release_specifies_the_gesture_as_a_condition:
  fixes matthew john :: "'w"
    and namesHands :: "'w \<Rightarrow> bool"
    and required :: "bool"
  assumes "\<not> namesHands matthew \<and> \<not> namesHands john"
    "required \<longrightarrow> namesHands matthew \<or> namesHands john"
  shows "\<not> required"
  using assms by blast

lemma a_gesture_required_to_signify_a_superabundant_gift_can_be_required_in_confirmation_while_remaining_unnecessary_for_remission:
  fixes penance confirmation :: "'r"
    and requiresHands fullerSign :: "'r \<Rightarrow> bool"
  assumes "\<not> fullerSign penance"
    "\<forall> r. requiresHands r \<longrightarrow> fullerSign r"
    "requiresHands confirmation"
  shows "requiresHands confirmation \<and> \<not> requiresHands penance"
proof -
  have h: "\<not> requiresHands penance" by (rule a_gesture_denoting_a_fuller_gift_is_not_made_necessary_by_simple_remission[where penance=penance and requiresImposition=requiresHands and requiresFullerSign=fullerSign, OF assms(1,2)])
  from h assms(3) show ?thesis by blast
qed

lemma the_gloss_about_good_will_would_remove_the_need_for_repentance_if_it_excluded_every_kind_of_sorrow_in_every_good_will:
  fixes willing :: "'p"
    and goodwill sorrow repents :: "'p \<Rightarrow> bool"
  assumes "goodwill willing"
    "\<forall> p. goodwill p \<longrightarrow> \<not> sorrow p"
    "\<forall> p. repents p \<longrightarrow> sorrow p"
  shows "\<not> repents willing"
  using assms by blast

lemma the_uninterrupted_good_will_of_the_psalm_gloss_and_the_restoration_of_a_previously_lost_will_are_different_cases:
  fixes intact returning :: "'p"
    and goodwill interrupted restored needsSorrow :: "'p \<Rightarrow> bool"
  assumes "goodwill intact \<and> \<not> needsSorrow intact"
    "goodwill returning \<and> interrupted returning \<and> restored returning"
    "\<forall> p. interrupted p \<longrightarrow> restored p \<longrightarrow> needsSorrow p"
  shows "(goodwill intact \<and> goodwill returning) \<and> (needsSorrow returning \<and> \<not> needsSorrow intact)"
  using assms by blast

lemma the_references_to_charity_faith_and_mercy_do_not_yield_a_case_without_penance_unless_their_joint_presence_without_it_is_possible:
  fixes person :: "'p"
    and charity faith mercy repents cleansed :: "'p \<Rightarrow> bool"
  assumes "charity person \<and> faith person \<and> mercy person"
    "\<forall> p. charity p \<longrightarrow> faith p \<longrightarrow> mercy p \<longrightarrow> cleansed p"
    "\<not> repents person"
  shows "\<not> (\<forall> p. cleansed p \<longrightarrow> repents p)"
  using assms by blast

lemma after_a_fault_the_three_virtues_direct_the_person_toward_reconciliation_sacramental_help_and_the_remedy_of_ones_own_misery:
  fixes person :: "'p"
    and fallen charity faith mercy seeksFriend seeksChrist helpsOwnMisery :: "'p \<Rightarrow> bool"
  assumes "fallen person"
    "charity person \<and> faith person \<and> mercy person"
    "\<forall> p. fallen p \<longrightarrow> charity p \<longrightarrow> seeksFriend p"
    "\<forall> p. fallen p \<longrightarrow> faith p \<longrightarrow> seeksChrist p"
    "\<forall> p. fallen p \<longrightarrow> mercy p \<longrightarrow> helpsOwnMisery p"
  shows "seeksFriend person \<and> seeksChrist person \<and> helpsOwnMisery person"
  using assms by blast

lemma the_pardon_in_john_eight_would_defeat_an_unqualified_necessity_if_exterior_administration_were_required_even_of_christ:
  fixes woman :: "'p"
    and forgiven receivedExterior :: "'p \<Rightarrow> bool"
  assumes "forgiven woman"
    "\<not> receivedExterior woman"
  shows "\<not> (\<forall> p. forgiven p \<longrightarrow> receivedExterior p)"
  using assms by blast

lemma the_exterior_rite_can_be_absent_in_christs_exceptional_pardon_while_an_interior_act_of_repentance_is_present:
  fixes woman :: "'p"
    and forgiven receivedExterior movedByGrace repents :: "'p \<Rightarrow> bool"
  assumes "forgiven woman"
    "\<not> receivedExterior woman"
    "movedByGrace woman"
    "\<forall> p. movedByGrace p \<longrightarrow> repents p"
  shows "(repents woman \<and> \<not> receivedExterior woman) \<and> \<not> (\<forall> p. forgiven p \<longrightarrow> receivedExterior p)"
proof -
  have h: "\<not> (\<forall>p. forgiven p \<longrightarrow> receivedExterior p)" by (rule the_remission_in_luke_seven_exhibits_a_sacramental_effect_given_without_the_exterior_rite[where woman=woman and remitted=forgiven and receivedRite=receivedExterior, OF assms(1,2)])
  from h assms(2-4) show ?thesis by blast
qed

lemma the_warning_in_luke_thirteen_yields_a_necessary_condition_of_escape_for_the_person_addressed:
  fixes hearer :: "'p"
    and repents perishes :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. \<not> repents p \<longrightarrow> perishes p"
    "\<not> perishes hearer"
  shows "repents hearer"
  using assms by blast

lemma the_necessity_of_cooperating_with_grace_after_a_fall_and_the_integrity_of_an_unfallen_person_have_different_hypotheses:
  fixes fallen intact :: "'p"
    and graveFault needsRemedy saved removal consents :: "'p \<Rightarrow> bool"
  assumes "graveFault fallen"
    "\<forall> p. graveFault p \<longrightarrow> needsRemedy p"
    "\<not> needsRemedy intact"
    "saved fallen"
    "\<forall> p. graveFault p \<longrightarrow> saved p \<longrightarrow> removal p"
    "\<forall> p. removal p \<longrightarrow> consents p"
  shows "(needsRemedy fallen \<and> \<not> (\<forall> p. needsRemedy p)) \<and> consents fallen"
proof -
  have h: "needsRemedy fallen \<and> \<not> (\<forall>p. needsRemedy p)" by (rule a_remedy_can_be_necessary_under_a_condition_without_being_unconditionally_necessary[where fallen=fallen and preserved=intact and seriousFault=graveFault and needsPenance=needsRemedy, OF assms(1-3)])
  from h assms(1,4-6) show ?thesis by blast
qed

end
