theory The_Object_Of_Pretense_And_Its_Further_Ends_Disputed
  imports Signs_Of_Character_And_The_Intention_Of_A_Profession_Disputed
begin

lemma diversity_of_the_virtues_represented_does_not_entail_diversity_in_the_kind_of_representation:
  fixes represents :: "'a \<Rightarrow> 'v"
    and kind :: "'a \<Rightarrow> 'k"
    and fast gift :: "'a"
  assumes "represents fast \<noteq> represents gift"
    "\<forall> a b. kind a = kind b \<longrightarrow> represents a = represents b"
  shows "kind fast \<noteq> kind gift"
  using assms by blast

lemma a_relation_to_guile_excludes_opposition_to_truth_only_if_these_oppositions_are_exclusive:
  fixes involvesGuile opposesSimplicity opposesTruth :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "involvesGuile act"
    "\<forall> a. involvesGuile a \<longrightarrow> opposesSimplicity a"
    "\<forall> a. opposesSimplicity a \<longrightarrow> \<not> opposesTruth a"
  shows "\<not> opposesTruth act"
  using assms by blast

lemma classifying_hypocrisy_by_glory_or_gain_requires_taking_a_further_end_as_its_specifying_end:
  fixes remote specifying :: "'a \<Rightarrow> 'g"
    and pretense :: "'a"
    and gain :: "'g"
  assumes "remote pretense = gain"
    "\<forall> a. specifying a = remote a"
  shows "specifying pretense = gain"
  using assms by blast

lemma the_direct_opposition_of_hypocrisy_to_truth_follows_by_its_false_representation_of_character:
  fixes feignsVirtue misrepresentsSelf directlyOpposesTruth :: "'a \<Rightarrow> bool"
    and hypocrisy :: "'a"
  assumes "feignsVirtue hypocrisy"
    "\<forall> a. feignsVirtue a \<longrightarrow> misrepresentsSelf a"
    "\<forall> a. misrepresentsSelf a \<longrightarrow> directlyOpposesTruth a"
  shows "directlyOpposesTruth hypocrisy"
  by (rule direct_opposition_of_hypocrisy_follows_its_representational_object[where feignsVirtue=feignsVirtue and misrepresentsSelf=misrepresentsSelf]) (use assms in auto)+

lemma seeking_the_appearance_of_a_virtue_and_seeking_to_possess_it_are_distinct_ends:
  fixes seeksAppearance seeksPossession :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and act :: "'a"
    and virtue :: "'v"
  assumes "seeksAppearance act virtue"
    "\<not> seeksPossession act virtue"
  shows "\<not> (\<forall> a v. seeksAppearance a v \<longrightarrow> seeksPossession a v)"
  using assms by blast

lemma agreement_of_the_inward_and_professed_end_excludes_the_duplicity_to_which_simplicity_is_opposed:
  fixes professed intended :: "'a \<Rightarrow> 'g"
    and duplicitous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "professed act = intended act"
    "\<forall> a. duplicitous a \<longrightarrow> professed a \<noteq> intended a"
  shows "\<not> duplicitous act"
  by (rule simplicity_excludes_a_mismatch_between_the_intended_and_professed_end[where professes=professed and intends=intended]) (use assms in auto)+

lemma the_proximate_end_identifying_pretense_can_be_present_even_without_a_further_purpose_of_gain_or_glory:
  fixes showsFalsePersona seeksGain seeksGlory :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "showsFalsePersona act"
    "\<not> seeksGain act"
    "\<not> seeksGlory act"
  shows "\<not> (\<forall> a. showsFalsePersona a \<longrightarrow> seeksGain a \<or> seeksGlory a)"
  using assms by blast

lemma the_argument_from_the_glosses_requires_their_comparison_to_apply_to_every_case_of_pretense:
  fixes hypocritical atLeastAsGraveAsMortal mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. hypocritical a \<longrightarrow> atLeastAsGraveAsMortal a"
    "\<forall> a. atLeastAsGraveAsMortal a \<longrightarrow> mortal a"
  shows "\<forall> a. hypocritical a \<longrightarrow> mortal a"
  using assms by blast

lemma the_appeal_to_gregory_depends_on_taking_malice_in_the_maximally_grave_sense_in_every_case:
  fixes hypocritical fromMalice againstSpirit grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. hypocritical a \<longrightarrow> fromMalice a"
    "\<forall> a. fromMalice a \<longrightarrow> againstSpirit a"
    "\<forall> a. againstSpirit a \<longrightarrow> grave a"
  shows "\<forall> a. hypocritical a \<longrightarrow> grave a"
  using assms by blast

lemma the_reading_of_jobs_exclusion_from_divine_vision_requires_the_scriptural_sense_of_hypocrite:
  fixes calledHypocrite excludedFromVision mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. calledHypocrite a \<longrightarrow> excludedFromVision a"
    "\<forall> a. excludedFromVision a \<longrightarrow> mortal a"
  shows "\<forall> a. calledHypocrite a \<longrightarrow> mortal a"
  using assms by blast

lemma the_comparison_with_lying_in_words_needs_a_corresponding_witness_for_lying_in_deeds:
  fixes verbalLie feigning grave :: "'a \<Rightarrow> bool"
    and corresponding :: "'a \<Rightarrow> 'a"
    and lie :: "'a"
  assumes "verbalLie lie"
    "\<not> grave lie"
    "\<forall> a. verbalLie a \<longrightarrow> feigning (corresponding a)"
    "\<forall> a. grave (corresponding a) \<longrightarrow> grave a"
  shows "\<exists> a. feigning a \<and> \<not> grave a"
  using assms by blast

lemma the_desire_to_appear_good_considered_alone_does_not_supply_an_end_contrary_to_charity:
  fixes endAgainstCharity graveByEnd :: "'a \<Rightarrow> bool"
    and appearance :: "'a"
  assumes "\<not> endAgainstCharity appearance"
    "\<forall> a. graveByEnd a \<longrightarrow> endAgainstCharity a"
  shows "\<not> graveByEnd appearance"
  using assms by blast

lemma deriving_gravity_from_vainglory_alone_would_require_a_grave_instance_of_vainglory:
  fixes motiveOf :: "'a \<Rightarrow> 'a"
    and grave graveByMotive :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "\<not> grave (motiveOf caseAct)"
    "\<forall> a. graveByMotive a \<longrightarrow> grave (motiveOf a)"
  shows "\<not> graveByMotive caseAct"
  using assms by blast

end
