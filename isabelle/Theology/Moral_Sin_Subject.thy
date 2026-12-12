theory Moral_Sin_Subject
  imports Moral_Sin_Gravity
begin

lemma will_is_a_subject_of_voluntary_fault:
  fixes principle subjectOf :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and voluntaryFault :: "'a \<Rightarrow> bool"
    and will :: "'p"
    and a :: "'a"
  assumes "voluntaryFault a"
    "\<forall> x. voluntaryFault x \<longrightarrow> principle x will"
    "\<forall> x p. principle x p \<longrightarrow> subjectOf x p"
  shows "subjectOf a will"
  using assms by blast

lemma command_extends_voluntariness_to_other_powers:
  fixes commanded eligible :: "'p \<Rightarrow> bool"
    and faculty will :: "'p"
  assumes "faculty \<noteq> will"
    "commanded faculty"
    "\<forall> p. commanded p \<longrightarrow> eligible p"
  shows "\<exists> p. p \<noteq> will \<and> eligible p"
  using assms by blast

lemma sensitive_appetite_can_participate_in_voluntary_disorder:
  fixes voluntary disordered culpable :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "voluntary movement"
    "disordered movement"
    "\<forall> x. voluntary x \<longrightarrow> disordered x \<longrightarrow> culpable x"
  shows "culpable movement"
  using assms by blast

lemma sensitive_appetite_alone_cannot_reverse_the_last_end:
  fixes canOrderLastEnd capableMortal :: "'p \<Rightarrow> bool"
    and sense :: "'p"
  assumes "\<not> canOrderLastEnd sense"
    "\<forall> p. capableMortal p \<longrightarrow> canOrderLastEnd p"
  shows "\<not> capableMortal sense"
  using assms by blast

lemma culpable_error_requires_the_possibility_and_duty_of_knowing:
  fixes fails knowsPossible dutyToKnow negligent :: "'a \<Rightarrow> bool"
    and caseAtHand :: "'a"
  assumes "fails caseAtHand"
    "knowsPossible caseAtHand"
    "dutyToKnow caseAtHand"
    "\<forall> x. fails x \<longrightarrow> knowsPossible x \<longrightarrow> dutyToKnow x \<longrightarrow> negligent x"
  shows "negligent caseAtHand"
  using assms by blast

lemma deliberately_allowing_disorder_implicates_reason:
  fixes judgedDisordered canRestrain permits failureOfDirection :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "judgedDisordered movement"
    "canRestrain movement"
    "permits movement"
    "\<forall> x. judgedDisordered x \<longrightarrow> canRestrain x \<longrightarrow> permits x \<longrightarrow> failureOfDirection x"
  shows "failureOfDirection movement"
  using assms by blast

lemma final_consent_calls_on_the_higher_rule:
  fixes finalConsent lastJudgment higherReason :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "finalConsent a"
    "\<forall> x. finalConsent x \<longrightarrow> lastJudgment x"
    "\<forall> x. lastJudgment x \<longrightarrow> higherReason x"
  shows "higherReason a"
  using assms by blast

lemma consent_to_delight_can_conform_the_will_to_its_object:
  fixes consentsToDelightInGraveAct conformsToGraveObject mortal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "consentsToDelightInGraveAct a"
    "\<forall> x. consentsToDelightInGraveAct x \<longrightarrow> conformsToGraveObject x"
    "\<forall> x. conformsToGraveObject x \<longrightarrow> mortal x"
  shows "mortal a"
  using assms by blast

lemma higher_deliberation_does_not_change_a_venial_object_into_aversion:
  fixes consent retainsEnd mortal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "consent a"
    "retainsEnd a"
    "\<forall> x. mortal x \<longrightarrow> \<not> retainsEnd x"
  shows "consent a \<and> \<not> mortal a"
  using assms by blast

lemma a_sudden_movement_differs_from_deliberate_incredulity:
  fixes graveMatter deliberate mortal :: "'a \<Rightarrow> bool"
    and suggestion :: "'a"
  assumes "graveMatter suggestion"
    "\<not> deliberate suggestion"
    "\<forall> x. mortal x \<longrightarrow> deliberate x"
  shows "graveMatter suggestion \<and> \<not> mortal suggestion"
  using assms by blast

end
