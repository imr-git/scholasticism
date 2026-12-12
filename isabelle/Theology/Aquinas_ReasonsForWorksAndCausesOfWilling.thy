theory Aquinas_ReasonsForWorksAndCausesOfWilling
  imports Aquinas_TheFirstAgentAndIntellectualProduction
begin

lemma augustines_distinct_accounts_for_human_and_horse_do_not_suffice_without_a_rule_transferring_them_to_causes_of_willing:
  fixes human horse :: "'kind"
    and accountOf :: "'kind \<Rightarrow> 'kind"
    and explainsMaking causesWilling :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "accountOf human \<noteq> accountOf horse"
    "explainsMaking (accountOf human) human"
    "\<forall> x y. explainsMaking x y \<longrightarrow> causesWilling x y"
  shows "(\<exists> x. causesWilling x human) \<and> accountOf human \<noteq> accountOf horse"
  using assms by auto

lemma denying_created_causes_would_remove_the_subject_of_sciences_that_explain_natural_effects:
  fixes cause effect :: "'kind"
    and explainsNaturally :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and firstWillUncaused :: "bool"
  assumes "explainsNaturally cause effect"
    "firstWillUncaused \<longrightarrow> (\<forall> x y. \<not> explainsNaturally x y)"
  shows "\<not> firstWillUncaused"
  using assms by auto

lemma an_effect_with_a_created_prerequisite_excludes_an_unqualified_claim_of_sole_dependence:
  fixes later earlier :: "'kind"
    and presupposes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and solelyOnWill :: "'kind \<Rightarrow> bool"
    and uncaused :: "bool"
  assumes "presupposes later earlier"
    "\<forall> x y. presupposes x y \<longrightarrow> \<not> solelyOnWill x"
    "uncaused \<longrightarrow> (\<forall> x. solelyOnWill x)"
  shows "\<not> uncaused"
  using assms by auto

lemma augustines_priority_of_an_efficient_cause_excludes_a_prior_producer_of_the_supreme_will:
  fixes will :: "'kind"
    and produces greater :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. produces x y \<longrightarrow> greater x y"
    "\<forall> x. \<not> greater x will"
  shows "\<not> (\<exists> x. produces x will)"
  using a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle[where will=will and causes=produces and greater=greater, OF assms] .

lemma a_single_intuition_can_apprehend_a_principle_as_ground_of_a_conclusion_without_causing_itself:
  fixes seesPremise seesResult :: "'person"
    and premise result :: "'kind"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "seesPremise = seesResult"
    "grounds premise result"
    "\<forall> x. \<not> causes x x"
  shows "grounds premise result \<and> \<not> causes seesPremise seesResult"
  using assms by auto

lemma one_volition_can_will_a_means_for_an_end_without_an_earlier_volition_causing_the_later:
  fixes endAct meansAct :: "'person"
    and means endObject :: "'kind"
    and causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and orderedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "endAct = meansAct"
    "\<forall> x. \<not> causes x x"
    "orderedTo means endObject"
  shows "orderedTo means endObject \<and> \<not> causes endAct meansAct"
  using an_order_of_objects_without_causation_between_volitions[where endAct=endAct and meansAct=meansAct and means=means and endTerm=endObject and causes=causes and orderedTo=orderedTo, OF assms] .

lemma a_purpose_among_effects_provides_an_intelligible_reason_even_without_an_external_cause_of_the_volition:
  fixes means endObject :: "'kind"
    and intendedOrder :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and reasoned externalCause :: "bool"
  assumes "intendedOrder means endObject"
    "(\<exists> x y. intendedOrder x y) \<longrightarrow> reasoned"
    "\<not> externalCause"
  shows "reasoned \<and> \<not> (reasoned \<longrightarrow> externalCause)"
  using assms by auto

lemma a_real_proximate_cause_remains_an_object_of_science_within_the_order_of_the_first_will:
  fixes proximate effect :: "'kind"
    and produces dependentOnWill :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and scientificallyRelevant independentlyFirst :: "'kind \<Rightarrow> bool"
  assumes "produces proximate effect \<and> dependentOnWill proximate effect"
    "\<forall> x y. produces x y \<longrightarrow> scientificallyRelevant x"
    "\<forall> x y. dependentOnWill x y \<longrightarrow> \<not> independentlyFirst x"
  shows "scientificallyRelevant proximate \<and> \<not> independentlyFirst proximate"
  using assms by auto

lemma the_order_from_hands_through_intellect_to_human_life_yields_both_proximate_and_ultimate_purposes:
  fixes hands intellect human finalGood :: "'kind"
    and serves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "serves hands intellect \<and> serves intellect human \<and> serves human finalGood"
    "\<forall> x y z. serves x y \<longrightarrow> serves y z \<longrightarrow> serves x z"
  shows "serves hands intellect \<and> serves hands human \<and> serves hands finalGood"
  using assms(2)[rule_format,of hands intellect human] assms(2)[rule_format,of hands human finalGood] assms(1) by blast

end
