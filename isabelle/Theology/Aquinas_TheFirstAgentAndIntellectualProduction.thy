theory Aquinas_TheFirstAgentAndIntellectualProduction
  imports Aquinas_IndispensableMeansAndEternalChoice
begin

lemma transferring_every_feature_of_the_suns_illumination_to_divine_goodness_would_exclude_deliberate_production:
  fixes divineGiving sunlight :: "'kind"
    and deliberative voluntary :: "'kind \<Rightarrow> bool"
  assumes "\<not> deliberative sunlight"
    "deliberative divineGiving \<longrightarrow> deliberative sunlight"
    "\<forall> x. voluntary x \<longrightarrow> deliberative x"
  shows "\<not> voluntary divineGiving"
  using assms by auto

lemma the_analogy_with_fire_requires_treating_action_by_essence_and_action_by_will_as_exclusive:
  fixes god :: "'kind"
    and firstAgent actsByEssence actsByWill :: "'kind \<Rightarrow> bool"
  assumes "firstAgent god"
    "\<forall> x. firstAgent x \<longrightarrow> actsByEssence x"
    "\<forall> x. actsByEssence x \<longrightarrow> \<not> actsByWill x"
  shows "\<not> actsByWill god"
  using assms by auto

lemma reading_divine_goodness_as_the_kind_of_cause_by_which_fire_heats_would_exclude_willing:
  fixes creation :: "'kind"
    and fromGoodness byNaturalNecessity byWill :: "'kind \<Rightarrow> bool"
  assumes "fromGoodness creation"
    "\<forall> x. fromGoodness x \<longrightarrow> byNaturalNecessity x"
    "\<forall> x. byNaturalNecessity x \<longrightarrow> \<not> byWill x"
  shows "\<not> byWill creation"
  using assms by auto

lemma knowledge_as_cause_excludes_will_only_if_an_effect_has_one_causal_description:
  fixes knowledge will work :: "'kind"
    and explains :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains knowledge work"
    "knowledge \<noteq> will"
    "\<forall> x y. explains x work \<longrightarrow> explains y work \<longrightarrow> x = y"
  shows "\<not> explains will work"
  using assms by auto

lemma wisdoms_question_about_persistence_links_the_continuing_existence_of_a_creature_to_divine_willing:
  fixes creature :: "'kind"
    and persists willed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. \<not> willed x \<longrightarrow> \<not> persists x"
    "persists creature"
  shows "willed creature"
  using assms by auto

lemma an_agent_whose_end_must_be_assigned_by_an_intellect_cannot_be_first_without_intellectual_direction:
  fixes god :: "'kind"
    and naturalOnly intellectual :: "'kind \<Rightarrow> bool"
    and directs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "naturalOnly god \<or> intellectual god"
    "\<forall> x. naturalOnly x \<longrightarrow> (\<exists> y. directs y x)"
    "\<forall> y. \<not> directs y god"
  shows "intellectual god"
  using the_first_agent_acts_by_will[where god=god and naturalOnly=naturalOnly and intellectual=intellectual and directs=directs, OF assms] .

lemma a_determinate_finite_effect_requires_determination_when_its_source_lacks_any_finite_natural_limit:
  fixes work :: "'kind"
    and byNaturalNecessity intellectuallyDetermined finiteCreated unlimitedInBeing :: "'kind \<Rightarrow> bool"
  assumes "byNaturalNecessity work \<or> intellectuallyDetermined work"
    "\<forall> x. byNaturalNecessity x \<longrightarrow> unlimitedInBeing x"
    "\<forall> x. finiteCreated x \<longrightarrow> \<not> unlimitedInBeing x"
    "finiteCreated work"
  shows "intellectuallyDetermined work"
  using assms by auto

lemma the_intelligible_preexistence_of_an_effect_supplies_the_form_whose_execution_requires_inclination_to_act:
  fixes work :: "'kind"
    and preexists intelligible producedAccordingToForm executed commandedByWill :: "'kind \<Rightarrow> bool"
  assumes "preexists work \<and> executed work"
    "\<forall> x. preexists x \<longrightarrow> intelligible x"
    "\<forall> x. intelligible x \<longrightarrow> executed x \<longrightarrow> producedAccordingToForm x"
    "\<forall> x. producedAccordingToForm x \<longrightarrow> commandedByWill x"
  shows "intelligible work \<and> commandedByWill work"
  using assms by auto

lemma a_gift_available_to_every_capable_recipient_excludes_selective_withholding_without_excluding_choice_to_give:
  fixes capable receives :: "'kind \<Rightarrow> bool"
    and willsDistribution :: "bool"
  assumes "\<forall> x. capable x \<longrightarrow> receives x"
    "willsDistribution"
  shows "willsDistribution \<and> \<not> (\<exists> x. capable x \<and> \<not> receives x)"
  using assms by auto

lemma identity_of_will_and_understanding_with_the_essence_permits_action_through_each:
  fixes essence intellect will :: "'kind"
    and actsThrough :: "'kind \<Rightarrow> bool"
  assumes "essence = intellect \<and> essence = will"
    "actsThrough essence"
  shows "actsThrough intellect \<and> actsThrough will"
  using assms by auto

lemma goodness_can_be_the_reason_for_willing_a_creature_and_thereby_explain_its_existence:
  fixes goodness work :: "'kind"
    and reasonForWilling :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and willed existsAsEffect :: "'kind \<Rightarrow> bool"
  assumes "reasonForWilling goodness work"
    "\<forall> x. reasonForWilling goodness x \<longrightarrow> willed x"
    "\<forall> x. willed x \<longrightarrow> existsAsEffect x"
  shows "willed work \<and> existsAsEffect work"
  using assms by auto

lemma an_understood_form_can_be_unexecuted_while_a_directed_commanded_work_reaches_execution:
  fixes plan built :: "'kind"
    and understood commanded powerAvailable executed :: "'kind \<Rightarrow> bool"
  assumes "understood plan \<and> \<not> executed plan"
    "understood built \<and> commanded built \<and> powerAvailable built"
    "\<forall> x. understood x \<longrightarrow> commanded x \<longrightarrow> powerAvailable x \<longrightarrow> executed x"
  shows "executed built \<and> \<not> (\<forall> x. understood x \<longrightarrow> executed x)"
  using assms by auto

end
