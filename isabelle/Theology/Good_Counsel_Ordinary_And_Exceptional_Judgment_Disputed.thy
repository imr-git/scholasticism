theory Good_Counsel_Ordinary_And_Exceptional_Judgment_Disputed
  imports Forms_Of_Civic_And_Household_Prudence_Disputed Prudence_Counsel_And_Judgment
begin

lemma an_apparent_case_of_skillful_bad_counsel_excludes_virtue_only_if_the_skill_is_identified_with_eubulia:
  fixes virtue :: "'h \<Rightarrow> bool"
    and badUse :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and eubulia :: "'h"
    and proposedCounsel :: "'a"
  assumes "badUse proposedCounsel eubulia"
    "\<forall> a h. virtue h \<longrightarrow> \<not> badUse a h"
  shows "\<not> virtue eubulia"
  using assms by blast

lemma the_objection_from_doubt_treats_the_imperfection_of_an_inquirys_start_as_an_imperfection_of_its_habit:
  fixes beginsInDoubt perfect virtue :: "'h \<Rightarrow> bool"
    and eubulia :: "'h"
  assumes "beginsInDoubt eubulia"
    "\<forall> h. beginsInDoubt h \<longrightarrow> \<not> perfect h"
    "\<forall> h. virtue h \<longrightarrow> perfect h"
  shows "\<not> virtue eubulia"
  using assms by blast

lemma a_person_slow_at_a_particular_advisory_task_defeats_universal_skill_only_if_the_virtue_requires_it:
  fixes just slowInCase goodCounselEverywhere :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "just person \<and> slowInCase person"
    "\<forall> p. goodCounselEverywhere p \<longrightarrow> \<not> slowInCase p"
  shows "\<not> (\<forall> p. just p \<longrightarrow> goodCounselEverywhere p)"
  using assms by blast

lemma aristotles_account_of_rectitude_in_counsel_connects_eubulia_with_the_goodness_of_inquiry:
  fixes rightCounsel perfectsPracticalReason virtue :: "'h \<Rightarrow> bool"
    and eubulia :: "'h"
  assumes "rightCounsel eubulia"
    "\<forall> h. rightCounsel h \<longrightarrow> perfectsPracticalReason h"
    "\<forall> h. perfectsPracticalReason h \<longrightarrow> virtue h"
  shows "virtue eubulia"
  using assms by blast

definition passes_means_and_end :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "passes_means_and_end endGood meansGood = (endGood \<and> meansGood)"
lemma sound_counsel_excludes_both_a_bad_end_and_a_bad_means_to_a_good_end:
  "(\<forall>e m. passes_means_and_end e m = True \<longleftrightarrow> e = True \<and> m = True) \<and>
   (\<forall>m. passes_means_and_end False m = False) \<and> passes_means_and_end True False = False"
  by (simp add: passes_means_and_end_def)

lemma a_process_beginning_in_uncertainty_can_be_excellent_as_a_human_way_of_inquiring:
  fixes beginsInDoubt proceedsWell :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "beginsInDoubt inquiry"
    "proceedsWell inquiry"
  shows "\<not> (\<forall> a. beginsInDoubt a \<longrightarrow> \<not> proceedsWell a)"
  using assms by blast

lemma a_suitable_option_discovered_at_the_wrong_time_can_fail_a_condition_of_good_counsel:
  fixes findsMeans timely goodCounsel :: "'a \<Rightarrow> bool"
    and advice :: "'a"
  assumes "findsMeans advice"
    "\<not> timely advice"
    "\<forall> a. goodCounsel a \<longrightarrow> timely a"
  shows "findsMeans advice \<and> \<not> goodCounsel advice"
  using assms by blast

lemma being_good_at_counsel_identifies_two_habits_only_if_this_predication_singles_out_one_habit:
  fixes goodAtCounsel :: "'h \<Rightarrow> bool"
    and prudence eubulia :: "'h"
  assumes "goodAtCounsel prudence"
    "goodAtCounsel eubulia"
    "\<forall> x y. goodAtCounsel x \<longrightarrow> goodAtCounsel y \<longrightarrow> x = y"
  shows "prudence = eubulia"
  using assms by blast

lemma a_common_final_end_implies_identity_of_habit_only_if_it_determines_every_habits_species:
  fixes ultimate :: "'h \<Rightarrow> 'e"
    and eubulia prudence :: "'h"
  assumes "ultimate eubulia = ultimate prudence"
    "\<forall> x y. ultimate x = ultimate y \<longrightarrow> x = y"
  shows "eubulia = prudence"
  using assms by blast

lemma the_speculative_analogy_requires_the_same_habit_for_discovery_and_final_determination:
  fixes inquires decides :: "'h \<Rightarrow> bool"
    and eubulia prudence :: "'h"
  assumes "inquires eubulia"
    "decides prudence"
    "\<forall> x y. inquires x \<longrightarrow> decides y \<longrightarrow> x = y"
  shows "eubulia = prudence"
  using assms by blast

lemma a_directive_act_proper_to_prudence_and_absent_from_eubulia_separates_the_habits:
  fixes commands :: "'h \<Rightarrow> bool"
    and prudence eubulia :: "'h"
  assumes "commands prudence"
    "\<not> commands eubulia"
  shows "prudence \<noteq> eubulia"
  using assms by metis

lemma directing_an_inquiry_and_eliciting_that_inquiry_can_be_ascribed_to_different_habits:
  fixes directs elicits :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and prudence eubulia :: "'h"
    and inquiry :: "'a"
  assumes "directs prudence inquiry"
    "elicits eubulia inquiry"
    "\<not> elicits prudence inquiry"
  shows "directs prudence inquiry \<and> elicits eubulia inquiry \<and> prudence \<noteq> eubulia"
  using assms by metis

lemma the_proximate_order_of_counsel_and_judgment_to_command_explains_their_subordination_despite_a_shared_end:
  fixes perfectedAct :: "'h \<Rightarrow> 'a"
    and ordered :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and subordinate :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and counsel verdict prudence :: "'h"
  assumes "ordered (perfectedAct counsel) (perfectedAct prudence)"
    "ordered (perfectedAct verdict) (perfectedAct prudence)"
    "\<forall> x y. ordered (perfectedAct x) (perfectedAct y) \<longrightarrow> subordinate x y"
  shows "subordinate counsel prudence \<and> subordinate verdict prudence"
  using assms by (rule counsel_and_judgment_are_ordered_to_command)

lemma the_speculative_distinction_between_dialectical_discovery_and_demonstrative_determination_defeats_the_claim_of_a_single_proper_office:
  fixes proximateEnd :: "'h \<Rightarrow> 'e"
    and dialectic demonstration :: "'h"
    and discovery determination :: "'e"
  assumes "proximateEnd dialectic = discovery \<and> proximateEnd demonstration = determination"
    "discovery \<noteq> determination"
  shows "dialectic \<noteq> demonstration"
  using assms by metis

lemma identifying_natural_aptitude_with_the_finished_habit_underlies_the_objection_to_synesis_as_virtue:
  fixes whollyNatural virtue :: "'h \<Rightarrow> bool"
    and synesis :: "'h"
  assumes "whollyNatural synesis"
    "\<forall> h. virtue h \<longrightarrow> \<not> whollyNatural h"
  shows "\<not> virtue synesis"
  using assms by blast

lemma the_argument_from_sound_judgment_in_a_bad_person_assumes_a_judgment_alone_proves_the_habit:
  fixes judgesCorrectly morallyGood possessesSynesis :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "judgesCorrectly person \<and> \<not> morallyGood person"
    "\<forall> p. possessesSynesis p \<longrightarrow> morallyGood p"
  shows "\<not> (\<forall> p. judgesCorrectly p \<longrightarrow> possessesSynesis p)"
  using assms by blast

lemma making_every_defective_command_depend_on_defective_judgment_makes_correct_judgment_sufficient_for_correct_command:
  fixes soundJudgment soundCommand :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "soundJudgment act"
    "\<forall> a. \<not> soundCommand a \<longrightarrow> \<not> soundJudgment a"
  shows "\<not> (\<not> soundCommand act)"
  using assms by blast

lemma the_contrary_ranks_right_judgment_after_counsel_and_transfers_the_argument_for_excellence_to_it:
  fixes virtue :: "'h \<Rightarrow> bool"
    and higher :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and eubulia synesis :: "'h"
  assumes "virtue eubulia"
    "higher synesis eubulia"
    "\<forall> x y. higher x y \<longrightarrow> virtue y \<longrightarrow> virtue x"
  shows "virtue synesis"
  using assms by blast

lemma an_undistorting_representation_preserves_distinctions_between_objects_in_a_way_a_distorting_representation_need_not:
  fixes representation :: "'o \<Rightarrow> 'i"
    and readBack :: "'i \<Rightarrow> 'o"
    and first second :: "'o"
  assumes "\<forall> x. readBack (representation x) = x"
    "first \<noteq> second"
  shows "representation first \<noteq> representation second"
  using assms by metis

lemma correct_universal_assent_by_itself_does_not_secure_correct_judgment_in_a_particular_act:
  fixes assentsUniversal judgesThisCaseWell :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "assentsUniversal person"
    "\<not> judgesThisCaseWell person"
  shows "\<not> (\<forall> p. assentsUniversal p \<longrightarrow> judgesThisCaseWell p)"
  using assms by blast

lemma sound_judgment_can_stop_before_the_directive_act_required_for_application:
  "\<exists>p. prudential_counselled p \<and> prudential_judged p \<and> \<not> practical_application p"
  by (rule sound_deliberation_and_judgment_can_stop_before_command)

lemma requiring_synesis_to_cover_every_judgment_would_leave_no_uncovered_exception_for_gnome:
  fixes coveredBySynesis exceptional :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. coveredBySynesis c"
  shows "\<not> (\<exists> c. exceptional c \<and> \<not> coveredBySynesis c)"
  using assms by blast

datatype judgment_office = OrdinaryJudgment | ExceptionalJudgment
lemma one_kind_of_counsel_and_one_kind_of_command_do_not_force_one_kind_of_judgment:
  "\<exists>before :: judgment_office \<Rightarrow> unit. \<exists>after :: judgment_office \<Rightarrow> unit.
   before OrdinaryJudgment = before ExceptionalJudgment \<and>
   after OrdinaryJudgment = after ExceptionalJudgment \<and> OrdinaryJudgment \<noteq> ExceptionalJudgment"
  by simp

lemma the_objection_from_chance_treats_every_rare_exception_as_beyond_rational_judgment:
  fixes exceptional byChance rationallyJudged :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. exceptional c \<longrightarrow> byChance c"
    "\<forall> c. byChance c \<longrightarrow> \<not> rationallyJudged c"
  shows "\<forall> c. exceptional c \<longrightarrow> \<not> rationallyJudged c"
  using assms by blast

lemma aristotles_specific_name_for_gnome_enters_the_contrary_as_a_classificatory_authority:
  fixes separatelyClassified judgmentHabit :: "'h \<Rightarrow> bool"
    and gnome :: "'h"
  assumes "separatelyClassified gnome"
    "\<forall> h. separatelyClassified h \<longrightarrow> judgmentHabit h"
  shows "\<exists> h. separatelyClassified h \<and> judgmentHabit h"
  using assms by blast

lemma the_deposit_example_of_natural_law_supplies_a_case_outside_unrestricted_application_of_the_ordinary_rule:
  fixes deposit harmfulReturn dueReturn :: "'a \<Rightarrow> bool"
    and exceptional :: "'a"
  assumes "deposit exceptional"
    "harmfulReturn exceptional"
    "\<forall> x. harmfulReturn x \<longrightarrow> \<not> dueReturn x"
  shows "\<not> (\<forall> x. deposit x \<longrightarrow> dueReturn x)"
  using assms by (rule exception_to_returning_a_deposit_leaves_the_common_principle)

lemma a_shared_starting_point_of_inquiry_allows_two_different_proper_principles_of_judgment:
  fixes startsFrom judgesBy :: "'h \<Rightarrow> 'p"
    and ordinary exceptional :: "'h"
  assumes "startsFrom ordinary = startsFrom exceptional"
    "judgesBy ordinary \<noteq> judgesBy exceptional"
  shows "startsFrom ordinary = startsFrom exceptional \<and> ordinary \<noteq> exceptional"
  using assms by metis

lemma recognizing_some_exceptional_cases_does_not_require_the_universal_providence_ascribed_to_god:
  fixes exceptional humanRecognizes :: "'c \<Rightarrow> bool"
    and seen unseen :: "'c"
  assumes "exceptional seen \<and> humanRecognizes seen"
    "exceptional unseen \<and> \<not> humanRecognizes unseen"
  shows "(\<exists> c. exceptional c \<and> humanRecognizes c) \<and> \<not> (\<forall> c. exceptional c \<longrightarrow> humanRecognizes c)"
  using assms by blast

end
