theory Justice_And_Insult
  imports Justice_And_Advocates
begin

lemma a_gesture_can_have_the_dishonoring_significance_of_words:
  fixes gesture spoken signifiesContempt :: "'a \<Rightarrow> bool"
    and sign :: "'a"
  assumes "gesture sign"
    "\<not> spoken sign"
    "signifiesContempt sign"
  shows "\<exists> a. gesture a \<and> signifiesContempt a \<and> \<not> spoken a"
  using assms by blast

lemma a_joking_purpose_can_coexist_with_culpable_disregard_of_serious_harm:
  fixes intendedAsJoke gravelyCareless whollyExcused :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "intendedAsJoke speech"
    "gravelyCareless speech"
    "\<forall> a. whollyExcused a \<longrightarrow> \<not> gravelyCareless a"
  shows "intendedAsJoke speech \<and> \<not> whollyExcused speech"
  using assms by blast

lemma readiness_for_patience_need_not_require_silence_in_every_case:
  fixes patient repliesForOthers :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "patient person"
    "repliesForOthers person"
  shows "\<not> (\<forall> p. patient p \<longrightarrow> \<not> repliesForOthers p)"
  using assms by blast

lemma the_desire_for_retaliation_can_motivate_dishonoring_speech:
  fixes anger retaliationAim hurtfulSpeech :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "anger act"
    "\<forall> a. anger a \<longrightarrow> retaliationAim a"
    "hurtfulSpeech act"
  shows "retaliationAim act \<and> hurtfulSpeech act"
  using assms by blast

end
