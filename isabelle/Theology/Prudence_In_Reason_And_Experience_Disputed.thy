theory Prudence_In_Reason_And_Experience_Disputed
  imports Folly_Impairment_And_Voluntary_Attention_Disputed Prudence_In_Action
begin

lemma taking_augustines_identification_of_prudence_with_love_as_identity_would_transfer_its_seat:
  fixes seatedInAppetite :: "'h \<Rightarrow> bool"
    and prudence love :: "'h"
  assumes "prudence = love"
    "seatedInAppetite love"
  shows "seatedInAppetite prudence"
  using assms by metis

lemma the_argument_from_choice_assumes_a_habit_is_seated_where_every_act_ascribed_to_it_is_seated:
  fixes ascribed :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and appetitiveAct :: "'a \<Rightarrow> bool"
    and appetitiveHabit :: "'h \<Rightarrow> bool"
    and choice :: "'a"
    and prudence :: "'h"
  assumes "ascribed choice prudence"
    "appetitiveAct choice"
    "\<forall> a h. ascribed a h \<longrightarrow> appetitiveAct a \<longrightarrow> appetitiveHabit h"
  shows "appetitiveHabit prudence"
  using assms by blast

lemma the_comparison_of_art_and_moral_virtue_turns_on_what_deliberate_error_reveals_about_each:
  fixes deliberateErrorCountsAgainst seatedInReason :: "'h \<Rightarrow> bool"
    and craft prudence :: "'h"
  assumes "\<not> deliberateErrorCountsAgainst craft \<and> deliberateErrorCountsAgainst prudence"
    "\<forall> x y. seatedInReason x \<longrightarrow> seatedInReason y \<longrightarrow> (deliberateErrorCountsAgainst x \<longleftrightarrow> deliberateErrorCountsAgainst y)"
    "seatedInReason craft"
  shows "\<not> seatedInReason prudence"
  using assms by blast

lemma augustines_second_description_assigns_knowledge_of_things_to_pursue_and_avoid_to_prudence:
  fixes concernsKnowledge cognitive :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "concernsKnowledge prudence"
    "\<forall> h. concernsKnowledge h \<longrightarrow> cognitive h"
  shows "cognitive prudence"
  using assms by blast

lemma to_move_reason_to_discern_and_to_elicit_discernment_are_distinguishable_attributions:
  fixes motivates elicits :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and love reason :: "'h"
    and discernment :: "'a"
  assumes "motivates love discernment"
    "elicits reason discernment"
    "\<not> elicits love discernment"
  shows "motivates love discernment \<and> elicits reason discernment \<and> love \<noteq> reason"
  using assms by metis

lemma direction_of_choice_by_counsel_preserves_the_appetitive_character_of_choice:
  fixes chosen movesToGood orderedByJudgment appetitive rationalForm :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> x. chosen x \<longrightarrow> movesToGood x \<and> orderedByJudgment x"
    "\<forall> x. movesToGood x \<longrightarrow> appetitive x"
    "\<forall> x. orderedByJudgment x \<longrightarrow> rationalForm x"
    "chosen act"
  shows "appetitive act \<and> rationalForm act"
  using assms by (rule choice_is_appetite_informed_by_reason)

lemma correct_consideration_with_a_failure_to_apply_it_defeats_the_inference_to_complete_prudence:
  fixes recognizes applies completePrudence :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "recognizes agent"
    "\<not> applies agent"
    "\<forall> p. completePrudence p \<longrightarrow> applies p"
  shows "\<not> (\<forall> p. recognizes p \<longrightarrow> completePrudence p)"
  using assms by blast

lemma the_objection_from_proverbs_treats_wisdom_for_a_person_as_wisdom_without_qualification:
  fixes primarilyContemplative :: "'h \<Rightarrow> bool"
    and prudence wisdom :: "'h"
  assumes "prudence = wisdom"
    "primarilyContemplative wisdom"
  shows "primarilyContemplative prudence"
  using assms by metis

lemma the_objection_from_ambrose_classifies_every_investigation_of_truth_as_speculative:
  fixes investigatesTruth speculative practicalPrudence :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "practicalPrudence inquiry \<and> investigatesTruth inquiry"
    "\<forall> a. investigatesTruth a \<longrightarrow> speculative a"
  shows "\<exists> a. practicalPrudence a \<and> speculative a"
  using assms by blast

lemma a_shared_subject_with_art_yields_speculative_prudence_only_under_an_extra_transfer_principle:
  fixes seat :: "'h \<Rightarrow> 's"
    and speculativeUse :: "'h \<Rightarrow> bool"
    and art prudence :: "'h"
  assumes "speculativeUse art"
    "seat art = seat prudence"
    "\<forall> x y. seat x = seat y \<longrightarrow> speculativeUse x \<longrightarrow> speculativeUse y"
  shows "speculativeUse prudence"
  using assms by blast

lemma aristotles_definition_restricts_prudence_to_the_reasoning_whose_object_is_action:
  fixes rightReasonForAction practical :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "rightReasonForAction prudence"
    "\<forall> h. rightReasonForAction h \<longrightarrow> practical h"
  shows "practical prudence"
  using assms by blast

lemma a_highest_cause_within_human_action_need_not_be_the_highest_cause_without_qualification:
  fixes humanEnd :: "'e \<Rightarrow> bool"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and wholeLife divineGood :: "'e"
  assumes "\<forall> x. humanEnd x \<longrightarrow> \<not> higher x wholeLife"
    "higher divineGood wholeLife"
  shows "\<not> humanEnd divineGood \<and> \<not> (\<forall> x. \<not> higher x wholeLife)"
  using assms by blast

lemma choosing_to_study_a_demonstration_can_leave_its_necessary_conclusion_unaffected:
  fixes contemplates :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and subjectToChoice :: "'a \<Rightarrow> bool"
    and necessary :: "'t \<Rightarrow> bool"
    and study :: "'a"
    and truth :: "'t"
  assumes "subjectToChoice study"
    "contemplates study truth"
    "necessary truth"
  shows "\<exists> a t. subjectToChoice a \<and> contemplates a t \<and> necessary t"
  using assms by blast

lemma the_settled_construction_of_a_syllogism_can_fall_under_art_without_requiring_counsel_as_to_its_rule:
  fixes settled negligible doubtful debated :: "'a \<Rightarrow> bool"
    and syllogism :: "'a"
  assumes "\<forall> x. debated x \<longrightarrow> doubtful x"
    "\<forall> x. settled x \<longrightarrow> \<not> doubtful x"
    "\<forall> x. negligible x \<longrightarrow> \<not> doubtful x"
    "settled syllogism"
  shows "\<not> debated syllogism"
proof (rule settled_or_negligible_matters_need_no_counsel[OF assms(1,2,3)])
  show "settled syllogism \<or> negligible syllogism" using assms(4) by blast
qed

lemma the_objection_about_universals_excludes_singular_prudential_judgment_by_restricting_all_rational_cognition:
  fixes rationallyKnown singular knownByPrudence :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. knownByPrudence x \<longrightarrow> rationallyKnown x"
    "\<forall> x. rationallyKnown x \<longrightarrow> \<not> singular x"
  shows "\<forall> x. knownByPrudence x \<longrightarrow> \<not> singular x"
  using assms by blast

lemma an_impossibility_of_exhaustive_enumeration_blocks_prudence_only_if_knowing_a_particular_requires_knowing_them_all:
  fixes known :: "'c \<Rightarrow> bool"
    and candidate :: "'c"
  assumes "\<not> (\<forall> c. known c)"
    "known candidate \<longrightarrow> (\<forall> c. known c)"
  shows "\<not> known candidate"
  using assms by blast

lemma keen_exterior_sensation_can_occur_in_someone_who_lacks_prudence:
  fixes keen prudent :: "'p \<Rightarrow> bool"
    and observer :: "'p"
  assumes "keen observer \<and> \<not> prudent observer"
  shows "\<not> (\<forall> p. keen p \<longrightarrow> prudent p)"
  using assms by blast

lemma the_ethics_assigns_knowledge_of_particulars_alongside_universals_to_the_prudent_person:
  fixes prudent knowsUniversal knowsParticular :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "\<forall> p. prudent p \<longrightarrow> knowsUniversal p \<and> knowsParticular p"
    "prudent agent"
  shows "knowsUniversal agent \<and> \<not> (knowsUniversal agent \<longrightarrow> \<not> knowsParticular agent)"
  using assms by blast

lemma application_of_a_universal_practical_rule_to_a_recognized_case_can_yield_a_singular_conclusion:
  fixes relevant due :: "'c \<Rightarrow> bool"
    and circumstance :: "'c"
  assumes "\<forall> c. relevant c \<longrightarrow> due c"
    "relevant circumstance"
  shows "due circumstance"
  using assms by (rule a_universal_rule_can_be_applied_when_a_particular_case_is_recognized)

lemma experience_can_reduce_unbounded_individual_cases_to_finitely_many_recurring_patterns:
  "\<exists>pattern :: nat \<times> bool \<Rightarrow> bool.
      (\<forall>n. pattern (n, True) \<noteq> pattern (n, False)) \<and>
      (\<forall>n. \<exists>m. n < m \<and> pattern (n, True) = pattern (m, True))"
  apply (rule exI[where x=snd])
  by auto

lemma memory_of_a_particular_experience_can_support_a_judgment_that_outward_sensation_alone_does_not_distinguish:
  fixes impression :: "'p \<Rightarrow> 's"
    and remembers judgesFromExperience :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "impression first = impression second"
    "remembers first \<and> \<not> remembers second"
    "\<forall> p. judgesFromExperience p \<longleftrightarrow> remembers p"
  shows "impression first = impression second \<and> judgesFromExperience first \<and> \<not> judgesFromExperience second"
  using assms by blast

lemma classifying_prudence_as_science_under_a_division_excluding_virtue_yields_the_objection_from_augustine:
  fixes science virtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "science prudence"
    "\<forall> h. science h \<longrightarrow> \<not> virtue h"
  shows "\<not> virtue prudence"
  using assms by blast

lemma the_objection_transfers_a_judgment_about_art_through_the_description_of_hirams_craft:
  fixes craft virtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "craft prudence"
    "\<forall> h. craft h \<longrightarrow> \<not> virtue h"
  shows "\<not> virtue prudence"
  using assms by blast

lemma the_objection_from_proverbs_takes_a_command_to_set_measure_as_evidence_that_prudence_can_be_excessive:
  fixes subjectToExcess virtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "subjectToExcess prudence"
    "\<forall> h. virtue h \<longrightarrow> \<not> subjectToExcess h"
  shows "\<not> virtue prudence"
  using assms by blast

lemma gregorys_enumeration_includes_prudence_among_the_four_virtues:
  fixes countedByGregory virtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "countedByGregory prudence"
    "\<forall> h. countedByGregory h \<longrightarrow> virtue h"
  shows "virtue prudence"
  using assms by blast

lemma a_broad_cognitive_designation_leaves_open_whether_prudence_is_science_in_the_narrower_division:
  fixes broadScience narrowScience :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "broadScience prudence"
    "\<not> narrowScience prudence"
  shows "\<not> (\<forall> h. broadScience h \<longrightarrow> narrowScience h)"
  using assms by blast

lemma an_art_with_uncertain_means_can_require_counsel_about_a_case_without_becoming_identical_to_prudence:
  fixes artCase requiresCounsel :: "'a \<Rightarrow> bool"
    and endOf :: "'a \<Rightarrow> 'e"
    and treatment :: "'a"
    and health wholeLife :: "'e"
  assumes "artCase treatment"
    "requiresCounsel treatment"
    "endOf treatment = health"
    "health \<noteq> wholeLife"
  shows "artCase treatment \<and> requiresCounsel treatment \<and> endOf treatment \<noteq> wholeLife"
  using assms by metis

lemma a_direction_to_measure_other_acts_by_prudence_can_be_fulfilled_without_making_prudence_its_own_object_of_measurement:
  fixes measures :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and prudence act :: "'h"
  assumes "measures prudence act"
    "act \<noteq> prudence"
  shows "\<exists> x. x \<noteq> prudence \<and> measures prudence x"
  using assms by blast

end
