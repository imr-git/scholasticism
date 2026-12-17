theory Capital_Vices_And_The_Relationship_Between_Gregorys_And_Isidores_Lists_Disputed
  imports The_Gravity_Of_Avarice_And_The_Kind_Of_Pleasure_Sought_Disputed Moral_Capital_Vices
begin

lemma the_objection_from_liberalitys_rank_requires_opposite_virtues_and_vices_to_have_matching_priority:
  fixes capital principalOpposite :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
  assumes "\<not> principalOpposite avarice"
    "\<forall> v. capital v \<longrightarrow> principalOpposite v"
  shows "\<not> capital avarice"
  using assms by blast

lemma the_argument_from_wealth_as_a_means_requires_every_principal_motive_to_be_an_ultimate_end:
  fixes ultimate guidesOtherChoices :: "'g \<Rightarrow> bool"
    and wealth :: "'g"
  assumes "\<not> ultimate wealth"
    "\<forall> g. guidesOtherChoices g \<longrightarrow> ultimate g"
  shows "\<not> guidesOtherChoices wealth"
  using assms by blast

lemma gregorys_account_of_avarice_as_an_effect_excludes_it_as_a_cause_only_given_an_exclusive_assumption:
  fixes arisesFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and avarice fear :: "'v"
  assumes "arisesFrom avarice fear"
    "\<forall> v w. arisesFrom v w \<longrightarrow> \<not> capital v"
  shows "\<not> capital avarice"
  using assms by blast

lemma gregorys_listing_of_avarice_as_capital_can_be_used_with_the_earlier_rule_of_direction_by_an_end:
  fixes forEndOf guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
    and act :: "'a"
  assumes "capital avarice"
    "forEndOf act avarice"
    "\<forall> a v. capital v \<longrightarrow> forEndOf a v \<longrightarrow> guidedBy a v"
  shows "guidedBy act avarice"
  by (rule a_capital_vice_directs_other_faults_by_the_end[where forEndOf=forEndOf and capital=capital]) (use assms in auto)+

lemma the_priorities_of_reason_and_of_sensible_desire_need_not_rank_opposing_habits_in_the_same_way:
  fixes principalForReason principalForSensibleDesire :: "'v \<Rightarrow> bool"
    and wealth :: "'v"
  assumes "principalForSensibleDesire wealth"
    "\<not> principalForReason wealth"
  shows "\<not> (\<forall> v. principalForSensibleDesire v \<longrightarrow> principalForReason v)"
  using assms by blast

lemma an_instrument_desired_for_its_many_possible_uses_can_itself_become_an_end_of_an_intermediate_choice:
  fixes purchasable desired :: "'g \<Rightarrow> bool"
    and pursuedForWealth :: "'a \<Rightarrow> bool"
    and undertakenFor :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and act :: "'a"
    and good :: "'g"
  assumes "undertakenFor act good"
    "desired good"
    "purchasable good"
    "\<forall> a g. undertakenFor a g \<longrightarrow> desired g \<longrightarrow> purchasable g \<longrightarrow> pursuedForWealth a"
  shows "pursuedForWealth act"
  by (rule the_exchangeability_of_money_makes_it_an_end_for_many_further_choices[where purchasable=purchasable and desired=desired and undertakenFor=undertakenFor and good=good]) (use assms in auto)+

lemma a_vice_can_be_motivated_by_another_and_in_turn_motivate_a_further_fault:
  fixes motivates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and fear avarice secondary :: "'v"
  assumes "motivates fear avarice"
    "motivates avarice secondary"
  shows "\<exists> v. (\<exists> prior. motivates prior v) \<and> (\<exists> later. motivates v later)"
  using assms by blast

lemma the_objection_from_varied_opposing_virtues_treats_a_daughter_as_if_it_had_to_share_its_parents_species:
  fixes species :: "'v \<Rightarrow> 'k"
    and daughterOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and avarice perjury :: "'v"
  assumes "species perjury \<noteq> species avarice"
    "\<forall> v w. daughterOf v w \<longrightarrow> species v = species w"
  shows "\<not> daughterOf perjury avarice"
  using assms by blast

lemma sharing_a_generic_description_of_deception_would_identify_two_entries_only_if_that_description_were_unique_to_one:
  fixes involvesDeception :: "'v \<Rightarrow> bool"
    and falseAssertion betrayal :: "'v"
  assumes "involvesDeception falseAssertion"
    "involvesDeception betrayal"
    "\<forall> v w. involvesDeception v \<longrightarrow> involvesDeception w \<longrightarrow> v = w"
  shows "falseAssertion = betrayal"
  using assms by blast

lemma a_longer_list_of_special_terms_challenges_a_shorter_list_only_if_it_has_an_entry_outside_its_headings:
  fixes fallsUnder :: "'i \<Rightarrow> 'g \<Rightarrow> bool"
    and item :: "'i"
  assumes "\<forall> g. \<not> fallsUnder item g"
  shows "\<not> (\<forall> i. \<exists> g. fallsUnder i g)"
  using assms by blast

lemma the_objection_from_aristotles_enumeration_requires_identifying_species_of_illiberality_with_further_faults_it_can_motivate:
  fixes speciesOfIlliberality daughterOfAvarice :: "'v \<Rightarrow> bool"
    and caseType :: "'v"
  assumes "speciesOfIlliberality caseType"
    "\<forall> v. speciesOfIlliberality v \<longrightarrow> daughterOfAvarice v"
  shows "daughterOfAvarice caseType"
  using assms by blast

lemma the_objection_from_tyranny_requires_every_person_committing_a_derived_fault_to_be_classed_under_illiberality:
  fixes unjustGrave classedIlliberal :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "unjustGrave caseAct"
    "\<not> classedIlliberal caseAct"
  shows "\<not> (\<forall> a. unjustGrave a \<longrightarrow> classedIlliberal a)"
  using assms by blast

lemma gregorys_enumeration_includes_hardness_toward_need_and_restlessness_about_gain_under_a_common_motive:
  fixes refusesMercy pursuesImproperGain motivatedByWealth :: "'a \<Rightarrow> bool"
    and refusal pursuit :: "'a"
  assumes "refusesMercy refusal"
    "pursuesImproperGain pursuit"
    "\<forall> a. refusesMercy a \<longrightarrow> motivatedByWealth a"
    "\<forall> a. pursuesImproperGain a \<longrightarrow> motivatedByWealth a"
  shows "motivatedByWealth refusal \<and> motivatedByWealth pursuit"
  by (rule retaining_and_acquiring_wealth_can_generate_different_secondary_vices[where refusesMercy=refusesMercy and deceivesForGain=pursuesImproperGain]) (use assms in auto)+

lemma a_fault_may_be_directed_toward_another_vices_end_while_remaining_distinct_in_species:
  fixes species :: "'v \<Rightarrow> 'k"
    and forEndOf daughterOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and fault avarice :: "'v"
  assumes "forEndOf fault avarice"
    "\<forall> v w. forEndOf v w \<longrightarrow> daughterOf v w"
    "species fault \<noteq> species avarice"
  shows "daughterOf fault avarice \<and> species fault \<noteq> species avarice"
  using assms by blast

datatype gregorian_fault = GregoryBetrayal | GregoryFraud | GregoryFalseAssertion | GregoryPerjury | GregoryRestlessness | GregoryViolence | GregoryHardness
datatype isidorian_fault = IsidoreLying | IsidoreFraud | IsidoreTheft | IsidorePerjury | IsidoreShamefulGain | IsidoreFalseWitness | IsidoreViolence | IsidoreInhumanity | IsidoreRapacity
fun broader_heading :: "isidorian_fault \<Rightarrow> gregorian_fault" where
  "broader_heading IsidoreLying = GregoryFalseAssertion" |
  "broader_heading IsidoreFalseWitness = GregoryFalseAssertion" |
  "broader_heading IsidoreFraud = GregoryFraud" |
  "broader_heading IsidoreTheft = GregoryFraud" |
  "broader_heading IsidorePerjury = GregoryPerjury" |
  "broader_heading IsidoreShamefulGain = GregoryRestlessness" |
  "broader_heading IsidoreViolence = GregoryViolence" |
  "broader_heading IsidoreRapacity = GregoryViolence" |
  "broader_heading IsidoreInhumanity = GregoryHardness"

lemma the_three_terms_referred_back_to_the_answer_are_distinct_entries_in_gregorys_classification:
  "GregoryBetrayal \<noteq> GregoryFraud \<and> GregoryFraud \<noteq> GregoryFalseAssertion \<and> GregoryBetrayal \<noteq> GregoryFalseAssertion"
  by simp

lemma isidores_terms_for_lying_and_false_witness_share_a_heading_and_the_indicated_reduction_need_not_reach_betrayal:
  "(broader_heading i = GregoryFalseAssertion \<longleftrightarrow> i = IsidoreLying \<or> i = IsidoreFalseWitness) \<and>
     broader_heading i \<noteq> GregoryBetrayal"
  by (cases i) simp_all

lemma small_gifts_and_no_gifts_can_differentiate_species_of_illiberality_without_asserting_a_causal_order_between_them:
  fixes small threshold :: nat
  assumes "0 < small" "small < threshold"
  shows "small \<noteq> 0 \<and> small < threshold"
  using assms by simp

lemma classification_of_grave_public_injustice_does_not_make_every_such_case_an_instance_of_ordinary_illiberality:
  fixes underOrdinaryMeasure illiberal tyrannicalInjustice :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "tyrannicalInjustice act"
    "\<not> underOrdinaryMeasure act"
    "\<forall> a. illiberal a \<longrightarrow> underOrdinaryMeasure a"
  shows "tyrannicalInjustice act \<and> \<not> illiberal act"
  using assms by blast

end
