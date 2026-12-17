theory Justice_And_Detraction
  imports Justice_And_Insult
begin

lemma reputation_and_honor_distinguish_detraction_from_insult:
  fixes goodHarmed :: "'a \<Rightarrow> 'g"
    and detraction insult :: "'a"
    and reputation honor :: "'g"
  assumes "goodHarmed detraction = reputation"
    "goodHarmed insult = honor"
    "reputation \<noteq> honor"
  shows "detraction \<noteq> insult"
  using assms by metis

lemma unjust_damage_to_reputation_can_give_rise_to_a_duty_of_repair:
  fixes unjustlyImpairsName deprivesOfGood owesRepair :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and speech :: "'a"
    and neighbor :: "'p"
  assumes "unjustlyImpairsName speech neighbor"
    "\<forall> a p. unjustlyImpairsName a p \<longrightarrow> deprivesOfGood a p"
    "\<forall> a p. deprivesOfGood a p \<longrightarrow> owesRepair a p"
  shows "owesRepair speech neighbor"
  using assms by blast

lemma the_kind_of_good_injured_and_the_acts_deliberateness_are_distinct_measures:
  fixes seriouslyHarms premeditated :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "seriouslyHarms utterance"
    "\<not> premeditated utterance"
  shows "\<not> (\<forall> a. seriouslyHarms a \<longrightarrow> premeditated a)"
  using assms by blast

lemma encouraging_detraction_can_make_the_hearer_a_participant:
  fixes encourages cooperates :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and unjustSpeech :: "'a \<Rightarrow> bool"
    and hearer :: "'p"
    and speech :: "'a"
  assumes "encourages hearer speech"
    "unjustSpeech speech"
    "\<forall> p a. encourages p a \<longrightarrow> unjustSpeech a \<longrightarrow> cooperates p a"
  shows "cooperates hearer speech"
  using assms by blast

end
