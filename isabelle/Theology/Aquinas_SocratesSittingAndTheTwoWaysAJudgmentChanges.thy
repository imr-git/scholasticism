theory Aquinas_SocratesSittingAndTheTwoWaysAJudgmentChanges
  imports Aquinas_EternalTruthAndTheTimesOfAJudgment
begin

lemma augustines_comparison_with_a_mutable_mind_excludes_equality_with_an_unchanging_standard:
  fixes mind standard :: "'kind"
    and varies :: "'kind \<Rightarrow> bool"
  assumes "varies mind"
    "\<not> varies standard"
  shows "standard \<noteq> mind \<and> varies mind \<and> \<not> varies standard"
  using assms by auto

lemma some_truth_remaining_at_every_change_would_yield_one_unchanging_truth_only_with_an_identity_condition:
  shows "(\<forall> t::bool. \<exists> s::bool. s = t) \<and> \<not> (\<exists> s::bool. \<forall> t::bool. s = t)"
  by auto

lemma fixed_sentence_meaning_secures_unvarying_truth_only_if_meaning_alone_decides_a_sentences_truth:
  fixes earlier later :: "'person"
    and meaningAt :: "'person \<Rightarrow> 'kind"
    and correctAt :: "'person \<Rightarrow> bool"
  assumes "meaningAt earlier = meaningAt later"
    "\<forall> s t. meaningAt s = meaningAt t \<longrightarrow> (correctAt s \<longleftrightarrow> correctAt t)"
  shows "correctAt earlier \<longleftrightarrow> correctAt later"
  using assms(2)[rule_format,of earlier later] assms(1) by blast

lemma one_event_would_fix_the_truth_of_its_three_tenses_only_if_reference_alone_determined_truth:
  fixes futureWords pastWords :: "'kind"
    and sitting :: "'person"
    and designates :: "'kind \<Rightarrow> 'person"
    and trueNow :: "'kind \<Rightarrow> bool"
  assumes "designates futureWords = sitting \<and> designates pastWords = sitting"
    "\<not> trueNow futureWords \<and> trueNow pastWords"
  shows "\<not> (\<forall> p q. designates p = designates q \<longrightarrow> (trueNow p \<longleftrightarrow> trueNow q))"
  using the_same_nativity_can_be_designated_by_tensed_expressions_whose_truth_conditions_differ[where futureWords=futureWords and pastWords=pastWords and birth=sitting and designates=designates and trueNow=trueNow, OF assms] by blast

lemma the_psalms_report_of_diminished_human_truth_requires_a_difference_over_time:
  fixes earlier later :: "'person"
    and presentAmong :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<exists> x. presentAmong earlier x \<and> \<not> presentAmong later x"
  shows "earlier \<noteq> later \<and> \<not> (\<forall> x. presentAmong earlier x \<longleftrightarrow> presentAmong later x)"
  using assms by blast

lemma a_true_opinion_can_become_false_when_only_the_judgment_changes_or_only_the_object_changes:
  fixes earlier later :: "'person"
    and opinion reality :: "'person \<Rightarrow> 'kind"
  assumes "opinion earlier = reality earlier"
  shows "(opinion earlier = opinion later \<longrightarrow> reality earlier \<noteq> reality later \<longrightarrow> opinion later \<noteq> reality later) \<and> (reality earlier = reality later \<longrightarrow> opinion earlier \<noteq> opinion later \<longrightarrow> opinion later \<noteq> reality later)"
  proof
  show "opinion earlier = opinion later \<longrightarrow> reality earlier \<noteq> reality later \<longrightarrow> opinion later \<noteq> reality later" using conformity_and_the_two_sources_of_variation[where earlier=earlier and later=later and appraisal=opinion and reality=reality, OF assms] by blast
  show "reality earlier = reality later \<longrightarrow> opinion earlier \<noteq> opinion later \<longrightarrow> opinion later \<noteq> reality later" using conformity_and_the_two_sources_of_variation[where earlier=earlier and later=later and appraisal=reality and reality=opinion, OF assms[symmetric]] by metis
qed

lemma a_fixed_divine_assessment_of_every_dated_fact_preserves_truth_across_changes_in_the_creature:
  fixes seated standing :: "'kind"
    and sits :: "'kind \<Rightarrow> bool"
    and knownSeatedAt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sits seated \<and> \<not> sits standing"
    "\<forall> s t. knownSeatedAt s t \<longleftrightarrow> sits t"
  shows "\<forall> s. knownSeatedAt s seated \<and> \<not> knownSeatedAt s standing"
  using a_tensed_statement_changes_truth_value_while_the_truth_about_each_date_stays_fixed[where sittingTime=seated and standingTime=standing and sits=sits and judgedSeatedAt=knownSeatedAt, OF assms] .

lemma augustines_unaltered_measure_is_compatible_with_several_degrees_of_human_recognition:
  fixes earlier later :: "'person"
    and standardSeen :: "'person \<Rightarrow> 'kind"
    and degree :: "'person \<Rightarrow> nat"
  assumes "standardSeen earlier = standardSeen later"
    "degree earlier < degree later"
  shows "standardSeen earlier = standardSeen later \<and> degree earlier \<noteq> degree later"
  using assms by auto

lemma a_particular_truth_can_cease_while_another_truth_remains:
  fixes sittingReport standingReport :: "'kind"
    and firstTrue laterTrue :: "'kind \<Rightarrow> bool"
  assumes "firstTrue sittingReport \<and> \<not> laterTrue sittingReport \<and> laterTrue standingReport"
  shows "(\<exists> x. firstTrue x \<and> \<not> laterTrue x) \<and> (\<exists> x. laterTrue x) \<and> sittingReport \<noteq> standingReport"
  using assms by auto

lemma the_assigned_meaning_of_socrates_sits_persists_while_its_assertoric_truth_changes:
  fixes seated risen :: "'kind"
    and sits retainsMeaning correctUse :: "'kind \<Rightarrow> bool"
  assumes "sits seated \<and> \<not> sits risen"
    "\<forall> t. retainsMeaning t"
    "\<forall> t. correctUse t \<longleftrightarrow> sits t"
  shows "(retainsMeaning seated \<and> correctUse seated) \<and> retainsMeaning risen \<and> \<not> correctUse risen"
  using assms by auto

lemma one_sitting_has_mutually_exclusive_past_present_and_future_positions_at_a_given_date:
  fixes spoken eventTime :: "nat"
  shows "(spoken < eventTime \<or> spoken = eventTime \<or> eventTime < spoken) \<and> \<not> (spoken < eventTime \<and> spoken = eventTime) \<and> \<not> (spoken < eventTime \<and> eventTime < spoken) \<and> \<not> (spoken = eventTime \<and> eventTime < spoken)"
  by linarith

end
