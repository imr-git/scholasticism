theory Aquinas_SupplementTwoJudgments
  imports Aquinas_SupplementPublicJudgmentAndEnumeration
begin

lemma a_second_hearing_of_the_same_person_violates_the_objections_rule_only_if_the_object_is_the_same:
  fixes first last :: "'kind"
    and matter :: "'kind \<Rightarrow> nat"
    and judged :: "'kind \<Rightarrow> bool"
  assumes "judged first"
    "first \<noteq> last"
    "matter first = matter last"
    "\<forall> a b. judged a \<longrightarrow> judged b \<longrightarrow> matter a = matter b \<longrightarrow> a = b"
  shows "\<not> judged last"
  using assms(1,2,3) assms(4)[rule_format, of first last] by blast

lemma an_already_executed_sentence_excludes_a_later_judgment_only_if_it_is_the_same_complete_sentence:
  fixes earlier last :: "nat"
    and fullEffect :: "bool"
  assumes "earlier < last"
    "fullEffect"
    "fullEffect \<longrightarrow> last \<le> earlier"
  shows "False"
  using assms by arith

lemma a_determined_individual_verdict_excludes_a_later_hearing_only_if_resolving_individual_doubt_is_its_only_end:
  fixes laterHearing individualDoubt resolved :: "bool"
  assumes "resolved"
    "resolved \<longrightarrow> \<not> individualDoubt"
    "laterHearing \<longrightarrow> individualDoubt"
  shows "\<not> laterHearing"
  using assms by auto

lemma matthews_ninevites_place_a_judicial_act_among_the_raised:
  fixes ninevite :: "'person"
    and rises participates judgesByComparison :: "'person \<Rightarrow> bool"
  assumes "rises ninevite \<and> judgesByComparison ninevite"
    "\<forall> p. judgesByComparison p \<longrightarrow> participates p"
  shows "\<exists> p. rises p \<and> participates p"
  using assms by auto

lemma the_judgment_named_in_johns_distinction_between_two_resurrections_supplies_a_judicial_end:
  fixes subject :: "'person"
    and didEvil risesToJudgment judgedAfter :: "'person \<Rightarrow> bool"
  assumes "didEvil subject"
    "\<forall> p. didEvil p \<longrightarrow> risesToJudgment p"
    "\<forall> p. risesToJudgment p \<longrightarrow> judgedAfter p"
  shows "\<exists> p. didEvil p \<and> judgedAfter p"
  using assms by auto

lemma governance_for_anothers_benefit_can_differ_from_a_final_public_order_according_to_each_persons_own_due:
  fixes witness :: "'person"
    and presentAward finalAward due :: "'person \<Rightarrow> nat"
  assumes "presentAward witness < due witness"
    "\<forall> p. finalAward p = due p"
  shows "(\<exists> p. presentAward p \<noteq> finalAward p) \<and> \<not> (\<forall> p. presentAward p = due p)"
  using assms(1) assms(2)[rule_format, of witness] by (metis less_irrefl)

lemma removing_the_end_of_mutual_temporal_improvement_removes_the_stated_reason_for_leaving_the_two_groups_mixed:
  fixes last :: "'kind"
    and mustMix canBenefit :: "'kind \<Rightarrow> bool"
  assumes "\<forall> stage. mustMix stage \<longrightarrow> canBenefit stage"
    "\<not> canBenefit last"
  shows "\<not> mustMix last"
  using assms by auto

lemma completion_of_one_penalty_in_two_respects_does_not_require_two_penalties_on_the_same_respect:
  fixes soul bodily :: "nat"
  assumes "0 < bodily"
  shows "(soul,0) \<noteq> (soul,bodily) \<and> fst (soul,0::nat) = fst (soul,bodily)"
  using assms by simp

lemma earlier_recompense_need_not_exhaust_the_completed_recompense_when_bodily_and_common_goods_are_added:
  fixes priorShare bodily common :: "nat"
  assumes "0 < bodily \<or> 0 < common"
  shows "priorShare < priorShare + bodily + common"
  using assms by arith

lemma everyone_knowing_their_own_outcome_does_not_yield_everyone_knowing_every_outcome:
  fixes first second :: "'person"
  assumes "first \<noteq> second"
  shows "(\<forall> (p::'person). p = p) \<and> \<not> (\<forall> (p::'person) q. p = q)"
  using assms by blast

lemma uncertainty_about_the_duration_between_two_dates_does_not_identify_the_mode_of_speech_without_a_timing_rule:
  fixes mental durationSettled vocal :: "bool"
  assumes "\<not> durationSettled"
    "mental \<longrightarrow> durationSettled"
    "mental \<or> vocal"
  shows "vocal"
  using assms by auto

lemma an_exclusive_class_of_hearers_would_preclude_identifying_that_hearing_with_a_universal_disclosure:
  fixes unbeliever :: "'person"
    and believes hears knows :: "'person \<Rightarrow> bool"
  assumes "\<not> believes unbeliever"
    "\<forall> p. hears p \<longrightarrow> believes p"
    "\<forall> p. knows p"
  shows "knows unbeliever \<and> \<not> hears unbeliever"
  using assms by auto

lemma bodily_visibility_implies_vocal_audibility_only_under_a_cross_sensory_parity_premise:
  fixes judge :: "'person"
    and visible publiclyIdentified vocal :: "'person \<Rightarrow> bool"
  assumes "visible judge"
    "\<forall> p. visible p \<longrightarrow> publiclyIdentified p"
    "\<forall> p. publiclyIdentified p \<longrightarrow> vocal p"
  shows "vocal judge"
  using assms by auto

lemma successive_distinct_utterances_cannot_all_occur_at_one_and_the_same_instant:
  fixes first second :: "nat"
    and spokenAt :: "nat \<Rightarrow> nat"
  assumes "spokenAt first < spokenAt second"
  shows "\<not> (\<exists> t. spokenAt first = t \<and> spokenAt second = t)"
  using successive_lamentation_precludes_a_single_instant_only_if_the_acts_of_attention_themselves_are_distinct_in_time[where first=first and second=second and timeOf=spokenAt] assms by blast

lemma a_sentence_corresponding_in_mode_to_inward_testimony_can_itself_be_understood_inwardly:
  fixes witness verdict :: "'kind"
    and mode :: "'kind \<Rightarrow> nat"
    and inward :: "nat"
  assumes "mode witness = inward"
    "mode verdict = mode witness"
  shows "mode verdict = inward"
  using assms by auto

lemma speaking_all_the_deeds_requires_at_least_the_lower_bound_which_rules_out_a_short_universal_reading:
  fixes entries lower reading speaking deadline :: "nat"
  assumes "entries * lower \<le> reading"
    "reading \<le> speaking"
    "deadline < entries * lower"
  shows "\<not> speaking \<le> deadline"
  using a_positive_uniform_reading_time_would_bound_the_number_of_entries_that_can_be_read_before_a_deadline[where entries=entries and lower=lower and deadline=deadline and totalTime=reading] assms by arith

lemma two_admissible_modes_with_different_durations_leave_the_duration_unsettled:
  fixes vocal mental :: "'kind"
    and possible :: "'kind \<Rightarrow> bool"
    and duration :: "'kind \<Rightarrow> nat"
  assumes "possible vocal \<and> possible mental"
    "duration mental < duration vocal"
  shows "\<not> (\<exists> n. \<forall> k. possible k \<longrightarrow> duration k = n)"
  using assms by (metis less_irrefl)

lemma a_universally_disclosed_history_is_compatible_with_a_rule_addressed_to_those_who_received_a_particular_law:
  fixes believer other :: "'person"
    and knows received judgedByWord :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. knows p"
    "received believer \<and> \<not> received other"
    "\<forall> p. judgedByWord p \<longleftrightarrow> received p"
  shows "knows believer \<and> knows other \<and> judgedByWord believer \<and> \<not> judgedByWord other"
  using assms by auto

lemma instant_identification_by_sight_does_not_give_a_zero_duration_for_articulating_distinct_entries:
  fixes appearance firstWord lastWord :: "nat"
  assumes "appearance = firstWord"
    "firstWord < lastWord"
  shows "appearance < lastWord \<and> appearance \<noteq> lastWord"
  using assms by arith

end
