theory Aquinas_PriorGiftsAndTheRootOfADebt
  imports Aquinas_CompassionReliefAndTheForgivenessOfAnOffense
begin

lemma judgment_without_mercy_is_a_counterexample_if_the_absence_of_release_excludes_every_kind_of_mercy:
  fixes sentence :: "'kind"
    and divineWork unreleased mercy :: "'kind \<Rightarrow> bool"
  assumes "divineWork sentence \<and> unreleased sentence"
    "\<forall> w. unreleased w \<longrightarrow> \<not> mercy w"
  shows "\<not> (\<forall> w. divineWork w \<longrightarrow> mercy w)"
  using assms by auto

lemma emphasizing_truth_for_israel_and_mercy_for_the_gentiles_yields_exclusion_only_with_an_exclusivity_premise:
  fixes jews gentiles :: "'kind"
    and attributedTruth attributedMercy just recipient :: "'kind \<Rightarrow> bool"
  assumes "attributedTruth jews \<and> attributedMercy gentiles"
    "recipient gentiles"
    "\<forall> x. attributedMercy x \<longrightarrow> \<not> just x"
  shows "attributedTruth jews \<and> \<not> (\<forall> x. recipient x \<longrightarrow> just x)"
  using assms by auto

lemma suffering_of_a_just_person_would_refute_universal_justice_if_every_such_affliction_were_unjust:
  fixes affliction :: "'kind"
    and divineWork affectsJust just :: "'kind \<Rightarrow> bool"
  assumes "divineWork affliction \<and> affectsJust affliction"
    "\<forall> x. affectsJust x \<longrightarrow> \<not> just x"
  shows "\<not> (\<forall> x. divineWork x \<longrightarrow> just x)"
  using assms by auto

lemma creation_ex_nihilo_would_exclude_both_justice_and_mercy_if_both_required_an_existing_subject_with_a_claim:
  fixes creation :: "'kind"
    and hasPriorSubject just merciful :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasPriorSubject creation"
    "\<forall> a. just a \<longrightarrow> hasPriorSubject a"
    "\<forall> a. merciful a \<longrightarrow> hasPriorSubject a"
  shows "\<not> just creation \<and> \<not> merciful creation"
  using assms by auto

lemma the_psalms_all_paths_formula_reaches_all_divine_works_given_the_relevant_scope_of_path:
  fixes divineWork path mercy truth just :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. divineWork x \<longrightarrow> path x"
    "\<forall> x. path x \<longrightarrow> mercy x \<and> truth x"
    "\<forall> x. truth x \<longrightarrow> just x"
  shows "\<forall> x. divineWork x \<longrightarrow> mercy x \<and> just x"
  using assms by auto

lemma a_claim_to_a_human_perfection_requires_an_unowed_ground_if_the_order_of_debts_is_well_founded:
  fixes claim :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and gratuitous fromMercy :: "'kind \<Rightarrow> bool"
  assumes "wfP prior"
    "\<forall> x. (\<not> (\<exists> p. prior p x)) \<longrightarrow> gratuitous x"
    "\<forall> x. gratuitous x \<longrightarrow> fromMercy x"
  shows "\<exists> r. in_series prior r claim \<and> gratuitous r \<and> fromMercy r"
  using a_claim_upon_a_gift_ultimately_has_a_free_ground[where claim=claim and priorGround=prior and gratuitous=gratuitous, OF assms(1,2)] assms(3) by blast

lemma the_wide_use_of_mercy_in_every_work_cannot_be_replaced_by_the_relief_of_preexisting_misery:
  fixes blessed :: "'kind"
    and benefits miserable relieved governed :: "'kind \<Rightarrow> bool"
  assumes "benefits blessed"
    "\<not> miserable blessed"
    "\<forall> p. relieved p \<longrightarrow> miserable p"
    "governed blessed"
  shows "governed blessed \<and> \<not> (\<forall> p. benefits p \<longrightarrow> relieved p)"
  using the_heavens_depend_on_divine_governance_in_the_absence_of_misery_in_the_strict_sense_of_mercy[where heavenly=blessed and benefits=benefits and miserable=miserable and relieved=relieved and governed=governed, OF assms] by blast

lemma a_gift_can_exceed_the_measure_required_for_due_order_while_preserving_that_order:
  fixes minimum extra actual :: "nat"
  assumes "0 < extra"
    "actual = minimum + extra"
  shows "minimum \<le> actual \<and> minimum < actual"
  using assms by presburger

lemma a_true_verdict_and_a_penalty_below_desert_satisfy_justice_and_mercy_without_requiring_release:
  fixes day :: "'kind"
    and penalty :: "'kind \<Rightarrow> nat"
    and desert :: "nat"
    and released relief trueVerdict :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. 0 < penalty t"
    "\<forall> t. penalty t < desert"
    "\<forall> t. released t \<longrightarrow> penalty t = 0"
    "\<forall> t. penalty t < desert \<longrightarrow> relief t"
    "trueVerdict day"
  shows "\<exists> t. trueVerdict t \<and> relief t \<and> \<not> released t"
  using the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy[where occasion=day and penalty=penalty and desert=desert and delivered=released and mercyByRelief=relief and trueVerdict=trueVerdict, OF assms] by blast

lemma charity_grounding_forgiveness_can_itself_be_a_gift_of_mercy:
  fixes woman :: "'kind"
    and infusedCharity loves pardoned :: "'kind \<Rightarrow> bool"
    and independentOfGift :: "'kind \<Rightarrow> bool"
  assumes "infusedCharity woman"
    "\<forall> p. infusedCharity p \<longrightarrow> loves p"
    "\<forall> p. loves p \<longrightarrow> pardoned p"
    "\<forall> p. infusedCharity p \<longrightarrow> \<not> independentOfGift p"
  shows "pardoned woman \<and> \<not> independentOfGift woman"
  using assms by auto

lemma the_two_debtors_supply_a_different_direction_of_explanation_for_the_womans_manifest_love:
  fixes greaterDebtor smallerDebtor :: "'kind"
    and forgiven love :: "'kind \<Rightarrow> nat"
  assumes "forgiven greaterDebtor = 500"
    "forgiven smallerDebtor = 50"
    "\<forall> x y. forgiven x < forgiven y \<longrightarrow> love x < love y"
  shows "forgiven smallerDebtor < forgiven greaterDebtor \<and> love smallerDebtor < love greaterDebtor"
  proof -
  have l: "forgiven smallerDebtor < forgiven greaterDebtor" using assms(1,2) by simp
  show ?thesis using l assms(3)[THEN spec[where x=smallerDebtor], THEN spec[where x=greaterDebtor], THEN mp, OF l] by blast
qed

lemma a_promise_to_the_patriarchs_can_supply_a_specific_ground_of_justice_without_exhausting_justice_in_conversion:
  fixes israel gentiles :: "'kind"
    and promiseToAncestors receivesMercy just :: "'kind \<Rightarrow> bool"
  assumes "promiseToAncestors israel \<and> \<not> promiseToAncestors gentiles"
    "just israel \<and> just gentiles"
    "receivesMercy israel \<and> receivesMercy gentiles"
  shows "(just israel \<and> receivesMercy israel) \<and> (just gentiles \<and> receivesMercy gentiles) \<and> \<not> (\<forall> p. just p \<longrightarrow> promiseToAncestors p)"
  using assms by auto

lemma a_corrective_and_directive_affliction_is_a_counterexample_to_the_exclusion_used_in_the_third_objection:
  fixes trial :: "'kind"
    and befallsJust purges directs correctiveGood :: "'kind \<Rightarrow> bool"
  assumes "befallsJust trial"
    "purges trial \<and> directs trial"
    "\<forall> a. purges a \<longrightarrow> directs a \<longrightarrow> correctiveGood a"
  shows "correctiveGood trial \<and> \<not> (\<forall> a. befallsJust a \<longrightarrow> \<not> correctiveGood a)"
  using assms by auto

lemma creation_can_agree_with_known_wisdom_when_no_created_subject_preexists:
  fixes work :: "'kind"
    and intended known existed made conforms receivesBeing :: "'kind \<Rightarrow> bool"
  assumes "intended work"
    "\<forall> x. intended x \<longrightarrow> known x"
    "\<forall> x. intended x \<longrightarrow> \<not> existed x"
    "made work"
    "\<forall> x. known x \<longrightarrow> made x \<longrightarrow> conforms x"
    "\<forall> x. made x \<longrightarrow> receivesBeing x"
  shows "conforms work \<and> receivesBeing work \<and> \<not> existed work"
  using a_created_thing_is_known_before_its_natural_existence[where work=work and aboutToMake=intended and knownBefore=known and existsBefore=existed, OF assms(1-3)] assms(4-6) by blast

end
