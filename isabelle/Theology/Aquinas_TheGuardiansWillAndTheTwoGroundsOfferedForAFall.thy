theory Aquinas_TheGuardiansWillAndTheTwoGroundsOfferedForAFall
  imports Force_Consent_And_Fear Aquinas_ThePermittedTrialAndTheGuardiansContinuingCharge
begin

lemma the_weeping_of_isaiahs_messengers_proves_sorrow_in_a_guardian_only_if_the_speaker_is_identified_and_the_affect_is_literal:
  fixes envoy guard :: "'agent"
    and weeps sad blessed :: "'agent \<Rightarrow> bool"
  assumes "weeps envoy"
    "\<forall> x. weeps x \<longrightarrow> sad x"
    "\<not> blessed envoy \<and> blessed guard"
    "\<forall> x. blessed x \<longrightarrow> \<not> sad x"
  shows "(sad envoy \<and> \<not> sad guard \<and> envoy \<noteq> guard) \<and> \<not> (\<forall> x y. weeps x \<longrightarrow> blessed y \<longrightarrow> sad y)"
  using assms by metis

lemma the_loss_of_a_ward_entails_sorrow_only_if_the_loss_opposes_the_will_under_the_respect_that_governs_the_actual_case:
  fixes loss :: "'event"
    and desiredInItself approvedInContext sad :: "'event \<Rightarrow> bool"
  assumes "\<not> desiredInItself loss"
    "approvedInContext loss"
    "\<forall> e. sad e \<longrightarrow> \<not> approvedInContext e"
  shows "(\<not> desiredInItself loss \<and> \<not> sad loss) \<and> \<not> (\<forall> e. \<not> desiredInItself e \<longrightarrow> sad e)"
  using assms by blast

lemma joy_over_repentance_supports_grief_at_a_fall_only_under_a_rule_transferring_the_opposition_of_events_to_affects:
  fixes change fall :: "'event"
    and opposite :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
    and joy grief :: "'event \<Rightarrow> bool"
  assumes "opposite change fall \<and> joy change"
    "joy fall"
    "\<forall> e. joy e \<longrightarrow> \<not> grief e"
  shows "(opposite change fall \<and> joy change \<and> \<not> grief fall) \<and> \<not> (\<forall> x y. opposite x y \<longrightarrow> joy x \<longrightarrow> grief y)"
  using assms by blast

lemma a_judgment_that_tests_ministerial_neglect_against_human_sloth_does_not_yet_find_the_guardian_guilty:
  fixes lapse :: "'case"
    and investigated ministerFailed humanIdle :: "'case \<Rightarrow> bool"
  assumes "investigated lapse"
    "\<forall> e. investigated e \<longrightarrow> ministerFailed e \<or> humanIdle e"
    "\<not> ministerFailed lapse"
  shows "(investigated lapse \<and> humanIdle lapse) \<and> \<not> (\<forall> e. investigated e \<longrightarrow> ministerFailed e)"
  using assms by blast

lemma the_reading_ignorance_requires_a_further_premise_to_establish_the_human_sloth_named_in_the_reply:
  fixes excused negligent :: "'case"
    and ignorant idle :: "'case \<Rightarrow> bool"
  assumes "ignorant excused \<and> \<not> idle excused"
    "ignorant negligent \<and> idle negligent"
  shows "(ignorant excused \<and> ignorant negligent \<and> excused \<noteq> negligent) \<and> \<not> (\<forall> c. ignorant c \<longrightarrow> idle c)"
  using assms by metis

lemma the_promised_absence_of_mourning_applies_to_a_guardian_if_the_guardian_already_possesses_that_completed_beatitude:
  fixes guard :: "'agent"
    and blessed guardianInGlory grieves :: "'agent \<Rightarrow> bool"
  assumes "guardianInGlory guard"
    "\<forall> a. guardianInGlory a \<longrightarrow> blessed a"
    "\<forall> a. blessed a \<longrightarrow> \<not> grieves a"
  shows "(blessed guard \<and> \<not> grieves guard) \<and> \<not> (\<exists> a. guardianInGlory a \<and> grieves a)"
  using assms by blast

lemma the_mariner_can_choose_the_loss_of_cargo_in_the_actual_storm_and_value_its_preservation_in_the_absence_of_that_peril:
  fixes cargo wreck :: "nat"
    and chooseLoss :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "0 < cargo"
    "cargo < wreck"
    "\<forall> a b. chooseLoss a b \<longleftrightarrow> a < b"
  shows "(chooseLoss cargo wreck \<and> \<not> chooseLoss cargo 0) \<and> \<not> (\<forall> other. chooseLoss cargo other)"
  using the_order_between_preserving_life_and_preserving_cargo_reverses_the_comparison_in_a_storm[where cargoLoss=cargo and wreckLoss=wreck, OF assms(1,2)] assms(3) by blast

lemma the_guardians_assent_to_a_just_permission_excludes_sorrow_without_making_the_sin_an_object_of_desire_in_itself:
  fixes lapse :: "'event"
    and desiredInItself contrary grieves included permitted :: "'event \<Rightarrow> bool"
  assumes "\<not> desiredInItself lapse"
    "permitted lapse"
    "\<forall> e. permitted e \<longrightarrow> included e"
    "\<forall> e. included e \<longrightarrow> \<not> contrary e"
    "\<forall> e. grieves e \<longrightarrow> contrary e"
  shows "(\<not> desiredInItself lapse \<and> permitted lapse \<and> \<not> grieves lapse) \<and> \<not> (\<forall> e. permitted e \<longrightarrow> desiredInItself e)"
  using sorrow_would_require_an_event_contrary_to_the_guardians_settled_will[where permitted=lapse and contraryToFinalWill=contrary and mourns=grieves and underJustice=included] assms by blast

lemma the_three_readings_of_isaiahs_messengers_assign_tears_to_different_bearers_or_in_different_senses:
  fixes envoy preacher angel :: "'agent"
    and grieves cares :: "'agent \<Rightarrow> bool"
    and literal allegorical figurative :: "'agent \<Rightarrow> bool"
  assumes "literal envoy \<and> allegorical preacher \<and> figurative angel"
    "grieves envoy \<and> grieves preacher"
    "cares angel \<and> \<not> grieves angel"
  shows "(literal envoy \<and> allegorical preacher \<and> figurative angel \<and> cares angel) \<and> envoy \<noteq> angel \<and> preacher \<noteq> angel"
  using assms by metis

lemma opposition_to_a_general_wish_cannot_by_itself_establish_opposition_to_the_settled_will:
  fixes loss :: "'event"
    and againstWish settledConflict permitted :: "'event \<Rightarrow> bool"
  assumes "againstWish loss"
    "permitted loss"
    "\<forall> e. permitted e \<longrightarrow> \<not> settledConflict e"
  shows "(againstWish loss \<and> \<not> settledConflict loss) \<and> \<not> (\<forall> e. againstWish e \<longrightarrow> settledConflict e)"
  using assms by blast

lemma joy_at_the_order_observed_in_both_cases_does_not_assign_the_same_moral_quality_to_repentance_and_sin:
  fixes repentance sin :: "'event"
    and intrinsicallyGood ordered joyAtOrder :: "'event \<Rightarrow> bool"
  assumes "intrinsicallyGood repentance \<and> \<not> intrinsicallyGood sin"
    "ordered repentance \<and> ordered sin"
    "\<forall> e. ordered e \<longrightarrow> joyAtOrder e"
  shows "(joyAtOrder repentance \<and> joyAtOrder sin \<and> repentance \<noteq> sin) \<and> \<not> (\<forall> e. joyAtOrder e \<longrightarrow> intrinsicallyGood e)"
  using assms by metis

lemma the_guardians_appearance_as_witness_against_the_wards_sloth_does_not_make_the_guardian_the_accused:
  fixes guard ward :: "'agent"
    and lapse :: "'case"
    and witness accused summoned :: "'agent \<Rightarrow> 'case \<Rightarrow> bool"
  assumes "witness guard lapse"
    "accused ward lapse"
    "\<forall> a c. witness a c \<longrightarrow> summoned a c \<and> \<not> accused a c"
  shows "(summoned guard lapse \<and> accused ward lapse \<and> guard \<noteq> ward) \<and> \<not> (\<forall> a c. summoned a c \<longrightarrow> accused a c)"
  using assms by metis

end
