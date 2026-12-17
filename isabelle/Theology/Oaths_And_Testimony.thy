theory Oaths_And_Testimony
  imports Vows_And_Promise
begin

lemma infallible_testimony_can_address_a_contingent_fact_outside_a_human_witnesses_knowledge:
  fixes knows :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and canWitness :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and human god :: "'p"
    and fact :: "'f"
  assumes "\<not> knows human fact"
    "\<forall> f. knows god f"
    "\<forall> p f. knows p f \<longrightarrow> canWitness p f"
  shows "canWitness god fact \<and> \<not> knows human fact"
  using assms by blast

lemma a_lawful_use_of_an_oath_does_not_license_its_careless_use:
  fixes resolvesNecessaryDispute frivolous lawful :: "'a \<Rightarrow> bool"
    and settlement idleOath :: "'a"
  assumes "resolvesNecessaryDispute settlement"
    "\<forall> a. resolvesNecessaryDispute a \<longrightarrow> lawful a"
    "frivolous idleOath"
    "\<forall> a. frivolous a \<longrightarrow> \<not> lawful a"
  shows "lawful settlement \<and> \<not> lawful idleOath"
  using assms by blast

lemma truth_of_an_oath_does_not_make_an_unjust_commitment_good:
  fixes truthful justContent goodUse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "truthful oath"
    "\<not> justContent oath"
    "\<forall> a. goodUse a \<longrightarrow> justContent a"
  shows "\<not> (\<forall> a. truthful a \<longrightarrow> goodUse a)"
  using assms by blast

lemma invoking_divine_testimony_acknowledges_superior_truth:
  fixes appealsToGod acknowledgesSuperiorTruth exhibitsReverence :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "appealsToGod oath"
    "\<forall> a. appealsToGod a \<longrightarrow> acknowledgesSuperiorTruth a"
    "\<forall> a. acknowledgesSuperiorTruth a \<longrightarrow> exhibitsReverence a"
  shows "exhibitsReverence oath"
  using assms by blast

lemma the_end_of_an_oath_limits_when_one_should_seek_it:
  fixes usedAsRemedy lacksNeed appropriateUse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "usedAsRemedy oath"
    "lacksNeed oath"
    "\<forall> a. usedAsRemedy a \<longrightarrow> appropriateUse a \<longrightarrow> \<not> lacksNeed a"
  shows "\<not> appropriateUse oath"
  using assms by blast

lemma an_oath_upon_the_gospel_can_refer_to_the_divine_witness:
  fixes manifests invokesThrough :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and principalWitness :: "'p \<Rightarrow> bool"
    and gospel :: "'s"
    and god :: "'p"
  assumes "manifests gospel god"
    "\<forall> s p. manifests s p \<longrightarrow> invokesThrough s p"
    "principalWitness god"
  shows "\<exists> p. invokesThrough gospel p \<and> principalWitness p"
  using assms by blast

lemma a_promissory_oath_concerns_what_the_speaker_can_rightly_perform:
  fixes bindsToPerform withinPower justContent :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "\<forall> a. bindsToPerform a \<longrightarrow> withinPower a"
    "\<forall> a. bindsToPerform a \<longrightarrow> justContent a"
    "\<not> withinPower undertaking \<or> \<not> justContent undertaking"
  shows "\<not> bindsToPerform undertaking"
  using assms by blast

lemma infidelity_and_irreverence_have_asymmetric_extension:
  fixes infidelity irreverence :: "'a \<Rightarrow> bool"
    and lesserFailure :: "'a"
  assumes "\<forall> a. infidelity a \<longrightarrow> irreverence a"
    "irreverence lesserFailure"
    "\<not> infidelity lesserFailure"
  shows "(\<forall> a. infidelity a \<longrightarrow> irreverence a) \<and> \<not> (\<forall> a. irreverence a \<longrightarrow> infidelity a)"
  using assms by blast

lemma a_harmful_particular_case_can_defeat_the_judgment_required_by_an_oath:
  fixes harmful soundJudgment enforceable :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "harmful oath"
    "\<forall> a. harmful a \<longrightarrow> \<not> soundJudgment a"
    "\<forall> a. enforceable a \<longrightarrow> soundJudgment a"
  shows "\<not> enforceable oath"
  using assms by blast

lemma a_priestly_office_does_not_exclude_every_occasion_for_an_oath:
  fixes priest graveSpiritualNeed maySwear :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "priest minister"
    "graveSpiritualNeed minister"
    "\<forall> p. priest p \<longrightarrow> graveSpiritualNeed p \<longrightarrow> maySwear p"
  shows "\<not> (\<forall> p. priest p \<longrightarrow> \<not> maySwear p)"
  using assms by blast

end
