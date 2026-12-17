theory The_Moral_Act_The_Teachers_Hearer_And_The_Future_Exercise_Of_Justice_Disputed
  imports The_Active_Life Lombard_Cardinal_Virtues_And_Fear_Arguments The_Delight_Of_The_Wayfarer_And_The_Charity_That_Endures_Disputed
begin

lemma gregorys_works_of_justice_can_be_principal_examples_without_exhausting_the_moral_acts_of_active_life:
  fixes moral active directlyOther :: "'a \<Rightarrow> bool"
    and alms moderation :: "'a"
  assumes "moral alms \<and> directlyOther alms"
    "moral moderation \<and> \<not> directlyOther moderation"
    "\<forall> a. moral a \<longrightarrow> active a"
  shows "active alms \<and> active moderation \<and> \<not> (\<forall> a. active a \<longrightarrow> directlyOther a)"
  using assms by blast

lemma primary_examples_of_neighbor_directed_justice_do_not_define_the_whole_scope_of_active_work:
  fixes moral active directlyOther :: "'a \<Rightarrow> bool"
    and alms moderation :: "'a"
  assumes "moral alms \<and> directlyOther alms"
    "moral moderation \<and> \<not> directlyOther moderation"
    "\<forall> a. moral a \<longrightarrow> active a"
  shows "active alms \<and> active moderation \<and> \<not> (\<forall> a. active a \<longrightarrow> directlyOther a)"
  by (rule gregorys_works_of_justice_can_be_principal_examples_without_exhausting_the_moral_acts_of_active_life[where moral=moral and active=active and directlyOther=directlyOther and alms=alms and moderation=moderation, OF assms])

lemma a_virtuous_action_can_benefit_a_neighbor_as_an_example_even_when_its_immediate_object_is_elsewhere:
  fixes exemplifies :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and directsOther :: "'a \<Rightarrow> bool"
    and observes learns :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and actOfVirtue :: "'a"
    and neighbor :: "'p"
  assumes "exemplifies actOfVirtue neighbor"
    "\<forall> a p. exemplifies a p \<longrightarrow> observes p a \<longrightarrow> learns p a"
    "observes neighbor actOfVirtue"
    "\<not> directsOther actOfVirtue"
  shows "learns neighbor actOfVirtue \<and> \<not> directsOther actOfVirtue"
  using assms by blast

lemma an_act_of_temperance_can_direct_another_by_example_without_becoming_an_act_of_distributive_justice:
  fixes exemplifies :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and directsOther :: "'a \<Rightarrow> bool"
    and observes learns :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and actOfVirtue :: "'a"
    and neighbor :: "'p"
  assumes "exemplifies actOfVirtue neighbor"
    "\<forall> a p. exemplifies a p \<longrightarrow> observes p a \<longrightarrow> learns p a"
    "observes neighbor actOfVirtue"
    "\<not> directsOther actOfVirtue"
  shows "learns neighbor actOfVirtue \<and> \<not> directsOther actOfVirtue"
  by (rule a_virtuous_action_can_benefit_a_neighbor_as_an_example_even_when_its_immediate_object_is_elsewhere[where exemplifies=exemplifies and directsOther=directsOther and observes=observes and learns=learns and actOfVirtue=actOfVirtue and neighbor=neighbor, OF assms])

lemma an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect:
  fixes active quiets removes prepares :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "active work"
    "quiets work"
    "\<forall> a. quiets a \<longrightarrow> removes a"
    "\<forall> a. removes a \<longrightarrow> prepares a"
  shows "active work \<and> prepares work"
proof
 show "active work" by (rule assms(1))
 show "prepares work" by (rule removing_disturbance_supplies_a_dispositive_role_in_contemplation[where quiets=quiets and removes=removes and prepares=prepares and virtue=work, OF assms(2-4)])
qed

lemma moral_works_can_be_active_in_themselves_and_preparatory_in_relation_to_the_contemplative_end:
  fixes active quiets removes prepares :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "active work"
    "quiets work"
    "\<forall> a. quiets a \<longrightarrow> removes a"
    "\<forall> a. removes a \<longrightarrow> prepares a"
  shows "active work \<and> prepares work"
  by (rule an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect[where active=active and quiets=quiets and removes=removes and prepares=prepares and work=work, OF assms])

lemma isidores_prior_exercise_of_good_work_supplies_a_preparation_for_a_purified_act_of_seeing:
  fixes active quiets removes prepares :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "active discipline"
    "quiets discipline"
    "\<forall> a. quiets a \<longrightarrow> removes a"
    "\<forall> a. removes a \<longrightarrow> prepares a"
  shows "active discipline \<and> prepares discipline"
  by (rule an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect[where active=active and quiets=quiets and removes=removes and prepares=prepares and work=discipline, OF assms])

lemma a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end:
  fixes directs :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and outward :: "'a \<Rightarrow> bool"
    and practical :: "'c \<Rightarrow> bool"
    and counsel :: "'c"
    and deed :: "'a"
  assumes "directs counsel deed"
    "outward deed"
    "\<forall> c a. directs c a \<longrightarrow> outward a \<longrightarrow> practical c"
  shows "practical counsel"
  by (rule right_practical_counsel_takes_its_classification_from_the_action_it_directs[where directs=directs and outward=outward and practical=practical and counsel=counsel and deed=deed, OF assms])

lemma prudences_membership_in_the_active_life_follows_the_end_of_its_directive_judgment:
  fixes directs :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and outward :: "'a \<Rightarrow> bool"
    and practical :: "'c \<Rightarrow> bool"
    and counsel :: "'c"
    and deed :: "'a"
  assumes "directs counsel deed"
    "outward deed"
    "\<forall> c a. directs c a \<longrightarrow> outward a \<longrightarrow> practical c"
  shows "practical counsel"
  by (rule a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end[where directs=directs and outward=outward and practical=practical and counsel=counsel and deed=deed, OF assms])

lemma leahs_dim_eyes_do_not_imply_poor_judgment_in_the_practical_matter_at_hand:
  fixes clearer lessClear :: "'c \<Rightarrow> bool"
    and practicalMatters separatedTruths :: "'c"
  assumes "clearer practicalMatters \<and> lessClear separatedTruths"
    "\<forall> c. clearer c \<longrightarrow> \<not> lessClear c"
  shows "practicalMatters \<noteq> separatedTruths \<and> \<not> (\<forall> c. lessClear c)"
  using assms by metis

lemma practical_experience_and_distraction_from_other_matters_can_change_two_different_judgments:
  fixes clearer lessClear :: "'c \<Rightarrow> bool"
    and practicalMatters separatedTruths :: "'c"
  assumes "clearer practicalMatters \<and> lessClear separatedTruths"
    "\<forall> c. clearer c \<longrightarrow> \<not> lessClear c"
  shows "practicalMatters \<noteq> separatedTruths \<and> \<not> (\<forall> c. lessClear c)"
  by (rule leahs_dim_eyes_do_not_imply_poor_judgment_in_the_practical_matter_at_hand[where clearer=clearer and lessClear=lessClear and practicalMatters=practicalMatters and separatedTruths=separatedTruths, OF assms])

lemma prudence_can_be_midway_by_subject_and_matter_without_defining_a_third_pattern_of_life:
  fixes intellectualSubject practicalMatter alternates :: "'e \<Rightarrow> bool"
    and counsel :: "'e"
  assumes "intellectualSubject counsel \<and> practicalMatter counsel"
    "\<not> alternates counsel"
  shows "\<not> (\<forall> e. intellectualSubject e \<longrightarrow> practicalMatter e \<longrightarrow> alternates e)"
  using assms by blast

lemma the_mixed_pattern_of_activities_is_distinct_from_the_practical_intellects_two_descriptions:
  fixes intellectualSubject practicalMatter alternates :: "'e \<Rightarrow> bool"
    and counsel :: "'e"
  assumes "intellectualSubject counsel \<and> practicalMatter counsel"
    "\<not> alternates counsel"
  shows "\<not> (\<forall> e. intellectualSubject e \<longrightarrow> practicalMatter e \<longrightarrow> alternates e)"
  by (rule prudence_can_be_midway_by_subject_and_matter_without_defining_a_third_pattern_of_life[where intellectualSubject=intellectualSubject and practicalMatter=practicalMatter and alternates=alternates and counsel=counsel, OF assms])

lemma aristotles_assignment_of_prudence_to_active_happiness_uses_the_work_prudence_directs:
  fixes directs :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and outward :: "'a \<Rightarrow> bool"
    and active :: "'c \<Rightarrow> bool"
    and judgmentAct :: "'c"
    and work :: "'a"
  assumes "directs judgmentAct work"
    "outward work"
    "\<forall> c a. directs c a \<longrightarrow> outward a \<longrightarrow> active c"
  shows "active judgmentAct"
  by (rule a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end[where directs=directs and outward=outward and practical=active and counsel=judgmentAct and deed=work, OF assms])

lemma a_truth_the_teacher_has_contemplated_can_become_the_subject_of_an_audible_instruction_to_another:
  fixes expresses :: "'s \<Rightarrow> 't \<Rightarrow> bool"
    and addresses :: "'s \<Rightarrow> 'h \<Rightarrow> bool"
    and contemplated :: "'t \<Rightarrow> bool"
    and teaching :: "'s"
    and truth :: "'t"
    and hearer :: "'h"
  assumes "expresses teaching truth"
    "contemplated truth"
    "addresses teaching hearer"
  shows "(\<exists> t. expresses teaching t \<and> contemplated t) \<and> (\<exists> h. addresses teaching h)"
  by (rule teaching_can_have_a_contemplative_subject_and_an_active_addressee[where expresses=expresses and addresses=addresses and contemplativeTruth=contemplated and teaching=teaching and truth=truth and learner=hearer, OF assms])

lemma gregorys_teacher_can_deliver_to_a_listener_a_truth_already_contemplated:
  fixes expresses :: "'s \<Rightarrow> 't \<Rightarrow> bool"
    and addresses :: "'s \<Rightarrow> 'h \<Rightarrow> bool"
    and contemplated :: "'t \<Rightarrow> bool"
    and teaching :: "'s"
    and truth :: "'t"
    and hearer :: "'h"
  assumes "expresses teaching truth"
    "contemplated truth"
    "addresses teaching hearer"
  shows "(\<exists> t. expresses teaching t \<and> contemplated t) \<and> (\<exists> h. addresses teaching h)"
  by (rule a_truth_the_teacher_has_contemplated_can_become_the_subject_of_an_audible_instruction_to_another[where expresses=expresses and addresses=addresses and contemplated=contemplated and teaching=teaching and truth=truth and hearer=hearer, OF assms])

lemma the_knowledge_expressed_by_a_teacher_and_the_understanding_sought_in_the_learner_are_distinct_relations:
  fixes knows :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and addresses :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and teacher learner :: "'p"
    and truth :: "'c"
  assumes "knows teacher truth"
    "\<not> knows learner truth"
    "addresses teacher learner"
  shows "teacher \<noteq> learner \<and> (\<exists> p. addresses teacher p \<and> \<not> knows p truth)"
  using assms by metis

lemma a_teacher_may_know_the_matter_which_a_learner_has_yet_to_understand:
  fixes knows :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and addresses :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and teacher learner :: "'p"
    and truth :: "'c"
  assumes "knows teacher truth"
    "\<not> knows learner truth"
    "addresses teacher learner"
  shows "teacher \<noteq> learner \<and> (\<exists> p. addresses teacher p \<and> \<not> knows p truth)"
  by (rule the_knowledge_expressed_by_a_teacher_and_the_understanding_sought_in_the_learner_are_distinct_relations[where knows=knows and addresses=addresses and teacher=teacher and learner=learner and truth=truth, OF assms])

lemma a_prayer_for_a_person_and_a_lesson_given_to_that_person_have_different_addressees:
  fixes benefits addresses :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and prayer lesson :: "'a"
    and neighbor :: "'p"
  assumes "benefits prayer neighbor \<and> \<not> addresses prayer neighbor"
    "benefits lesson neighbor \<and> addresses lesson neighbor"
  shows "prayer \<noteq> lesson \<and> \<not> (\<forall> a. benefits a neighbor \<longrightarrow> addresses a neighbor)"
  using assms by metis

lemma intercession_and_teaching_can_have_one_beneficiary_while_differing_in_outward_communication:
  fixes benefits addresses :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and prayer lesson :: "'a"
    and neighbor :: "'p"
  assumes "benefits prayer neighbor \<and> \<not> addresses prayer neighbor"
    "benefits lesson neighbor \<and> addresses lesson neighbor"
  shows "prayer \<noteq> lesson \<and> \<not> (\<forall> a. benefits a neighbor \<longrightarrow> addresses a neighbor)"
  by (rule a_prayer_for_a_person_and_a_lesson_given_to_that_person_have_different_addressees[where benefits=benefits and addresses=addresses and prayer=prayer and lesson=lesson and neighbor=neighbor, OF assms])

lemma feeding_and_teaching_can_be_grouped_under_service_to_a_recipient_with_a_need:
  fixes serves :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and active :: "'a \<Rightarrow> bool"
    and meal lesson :: "'a"
    and hungry learner :: "'p"
  assumes "serves meal hungry"
    "serves lesson learner"
    "\<forall> a p. serves a p \<longrightarrow> active a"
  shows "active meal \<and> active lesson"
  using assms by blast

lemma augustines_persistence_of_justice_after_misery_ceases_distinguishes_the_virtue_from_its_current_task:
  fixes glory :: "'t"
    and misery givesRelief subjectToGod just :: "'t \<Rightarrow> bool"
  assumes "\<not> misery glory"
    "\<forall> s. givesRelief s \<longrightarrow> misery s"
    "subjectToGod glory"
    "\<forall> s. subjectToGod s \<longrightarrow> just s"
  shows "just glory \<and> \<not> givesRelief glory"
  by (rule the_cessation_of_misery_ends_almsgiving_without_ending_justice[where glory=glory and misery=misery and givesRelief=givesRelief and subjectToGod=subjectToGod and just=just, OF assms])

lemma enduring_justice_and_the_cessation_of_the_earlier_work_of_relief_are_compatible_in_the_same_state:
  fixes glory :: "'t"
    and misery givesRelief subjectToGod just :: "'t \<Rightarrow> bool"
  assumes "\<not> misery glory"
    "\<forall> s. givesRelief s \<longrightarrow> misery s"
    "subjectToGod glory"
    "\<forall> s. subjectToGod s \<longrightarrow> just s"
  shows "just glory \<and> \<not> givesRelief glory"
  by (rule augustines_persistence_of_justice_after_misery_ceases_distinguishes_the_virtue_from_its_current_task[where glory=glory and misery=misery and givesRelief=givesRelief and subjectToGod=subjectToGod and just=just, OF assms])

lemma angelic_instruction_in_a_particular_ministry_does_not_require_one_angel_to_give_another_the_vision_of_god:
  fixes alreadyKnown taughtForNeed :: "'c \<Rightarrow> bool"
    and divineVision ministry :: "'c"
  assumes "alreadyKnown divineVision"
    "taughtForNeed ministry"
    "\<forall> c. taughtForNeed c \<longrightarrow> \<not> alreadyKnown c"
  shows "divineVision \<noteq> ministry \<and> \<not> taughtForNeed divineVision"
  using assms by metis

lemma the_contents_of_angelic_ministerial_instruction_need_not_include_what_all_see_directly:
  fixes alreadyKnown taughtForNeed :: "'c \<Rightarrow> bool"
    and divineVision ministry :: "'c"
  assumes "alreadyKnown divineVision"
    "taughtForNeed ministry"
    "\<forall> c. taughtForNeed c \<longrightarrow> \<not> alreadyKnown c"
  shows "divineVision \<noteq> ministry \<and> \<not> taughtForNeed divineVision"
  by (rule angelic_instruction_in_a_particular_ministry_does_not_require_one_angel_to_give_another_the_vision_of_god[where alreadyKnown=alreadyKnown and taughtForNeed=taughtForNeed and divineVision=divineVision and ministry=ministry, OF assms])

lemma relative_duration_of_present_work_and_contemplation_does_not_settle_which_mode_can_endure_after_this_life:
  fixes longerWork burden :: "'s \<Rightarrow> bool"
    and present completed :: "'s"
  assumes "longerWork present \<and> burden present"
    "\<not> burden completed"
    "\<forall> s. longerWork s \<longrightarrow> burden s"
  shows "longerWork present \<and> \<not> longerWork completed"
  using assms by blast

lemma the_present_obstacle_to_continuous_contemplation_cannot_supply_the_same_comparison_where_it_is_absent:
  fixes longerWork burden :: "'s \<Rightarrow> bool"
    and present completed :: "'s"
  assumes "longerWork present \<and> burden present"
    "\<not> burden completed"
    "\<forall> s. longerWork s \<longrightarrow> burden s"
  shows "longerWork present \<and> \<not> longerWork completed"
  by (rule relative_duration_of_present_work_and_contemplation_does_not_settle_which_mode_can_endure_after_this_life[where longerWork=longerWork and burden=burden and present=present and completed=completed, OF assms])

lemma gregorys_cessation_of_active_service_is_intelligible_for_a_ministry_which_requires_an_unmet_need:
  fixes need service :: "'t \<Rightarrow> bool"
    and fulfilled :: "'t"
  assumes "\<not> need fulfilled"
    "\<forall> t. service t \<longrightarrow> need t"
  shows "\<not> service fulfilled"
  by (rule ministry_to_a_remediable_need_ceases_where_that_need_has_ceased[where unrelievedNeed=need and relievesNeed=service and fulfilled=fulfilled, OF assms])

end
