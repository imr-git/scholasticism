theory Anger_And_Its_Measure
  imports Clemency_And_Meekness
begin

lemma anger_as_a_passion_can_be_governed_by_reason:
  fixes anger governedByReason viciousAnger :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "anger response"
    "governedByReason response"
    "\<forall> a. viciousAnger a \<longrightarrow> \<not> governedByReason a"
  shows "\<exists> a. anger a \<and> \<not> viciousAnger a"
  using assms by blast

lemma a_just_object_does_not_by_itself_secure_a_due_mode_of_anger:
  fixes justObject undueIntensity entirelyWellOrdered :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "justObject response"
    "undueIntensity response"
    "\<forall> a. entirelyWellOrdered a \<longrightarrow> \<not> undueIntensity a"
  shows "\<not> (\<forall> a. justObject a \<longrightarrow> entirelyWellOrdered a)"
  using assms by blast

lemma unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity:
  fixes willsGraveInjustice contraryToCharity gravelyDisordered :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "willsGraveInjustice response"
    "\<forall> a. willsGraveInjustice a \<longrightarrow> contraryToCharity a"
    "\<forall> a. contraryToCharity a \<longrightarrow> gravelyDisordered a"
  shows "gravelyDisordered response"
  using assms by blast

lemma anger_and_hatred_do_not_have_identical_intended_objects:
  fixes seeksRedress desiresEvilSimply seeksLoss :: "'a \<Rightarrow> bool"
    and anger :: "'a"
  assumes "seeksRedress anger"
    "\<forall> a. seeksRedress a \<longrightarrow> seeksLoss a"
    "\<not> desiresEvilSimply anger"
  shows "\<exists> a. seeksLoss a \<and> \<not> desiresEvilSimply a"
  using assms by blast

lemma quick_onset_and_long_retention_can_distinguish_cases_of_anger:
  fixes quickToAnger holdsAngerLong :: "'a \<Rightarrow> bool"
    and shortFlare slowGrudge :: "'a"
  assumes "quickToAnger shortFlare \<and> \<not> holdsAngerLong shortFlare"
    "\<not> quickToAnger slowGrudge \<and> holdsAngerLong slowGrudge"
  shows "(\<exists> a. quickToAnger a \<and> \<not> holdsAngerLong a) \<and> (\<exists> a. \<not> quickToAnger a \<and> holdsAngerLong a)"
  using assms by blast

lemma anger_can_origin_additional_faults_through_end_and_impulse:
  fixes apparentJustice motivatesByEnd hastyImpulse promptsHastyAct :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "apparentJustice response"
    "hastyImpulse response"
    "\<forall> a. apparentJustice a \<longrightarrow> motivatesByEnd a"
    "\<forall> a. hastyImpulse a \<longrightarrow> promptsHastyAct a"
  shows "motivatesByEnd response \<and> promptsHastyAct response"
  using assms by blast

lemma an_inward_grievance_can_disturb_speech_and_exterior_conduct:
  fixes angryPreoccupation disruptsSpeech disruptsAction :: "'a \<Rightarrow> bool"
    and grievance :: "'a"
  assumes "angryPreoccupation grievance"
    "\<forall> a. angryPreoccupation a \<longrightarrow> disruptsSpeech a"
    "\<forall> a. angryPreoccupation a \<longrightarrow> disruptsAction a"
  shows "disruptsSpeech grievance \<and> disruptsAction grievance"
  using assms by blast

lemma failure_to_will_a_due_correction_can_be_a_defect:
  fixes correctionDue declinesDueResponse rightlyOrdered :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "correctionDue response"
    "declinesDueResponse response"
    "\<forall> a. correctionDue a \<longrightarrow> rightlyOrdered a \<longrightarrow> \<not> declinesDueResponse a"
  shows "\<not> rightlyOrdered response"
  using assms by blast

end
