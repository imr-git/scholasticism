theory Adjuration_And_Authority
  imports Oaths_And_Testimony
begin

lemma sacred_invocation_does_not_create_jurisdiction_over_another:
  fixes subjectToSpeaker liableToCommand mayCompelByAdjuration :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "\<not> subjectToSpeaker other"
    "\<forall> p. liableToCommand p \<longrightarrow> subjectToSpeaker p"
    "\<forall> p. mayCompelByAdjuration p \<longrightarrow> liableToCommand p"
  shows "\<not> mayCompelByAdjuration other"
  using assms by blast

lemma resisting_an_adversary_and_asking_him_for_assistance_have_different_ends:
  fixes repelsHarm seeksAlliance allowedInOrdinaryCase :: "'a \<Rightarrow> bool"
    and resistance appeal :: "'a"
  assumes "repelsHarm resistance"
    "\<forall> a. repelsHarm a \<longrightarrow> allowedInOrdinaryCase a"
    "seeksAlliance appeal"
    "\<forall> a. seeksAlliance a \<longrightarrow> \<not> allowedInOrdinaryCase a"
  shows "allowedInOrdinaryCase resistance \<and> \<not> allowedInOrdinaryCase appeal"
  using assms by blast

lemma the_operative_addressee_can_differ_from_the_nonrational_thing_addressed:
  fixes canUnderstand actsAsMover :: "'p \<Rightarrow> bool"
    and creature mover :: "'p"
  assumes "\<not> canUnderstand creature"
    "canUnderstand mover"
    "actsAsMover mover"
  shows "\<exists> p. actsAsMover p \<and> p \<noteq> creature"
  using assms by metis

end
