theory Stages_And_Loss_Of_Charity_Disputed
  imports Growth_And_Perfect_Charity_Disputed
begin

lemma many_intermediate_degrees_refute_a_threefold_scheme_only_if_each_degree_must_be_a_different_stage:
  fixes stage :: "'d \<Rightarrow> 's"
    and first second :: "'d"
    and middle :: "'s"
  assumes "first \<noteq> second"
    "stage first = middle \<and> stage second = middle"
  shows "\<not> (\<forall> x y. stage x = stage y \<longrightarrow> x = y)"
  using assms by metis

lemma progress_by_a_beginner_refutes_the_claim_that_beginners_never_make_progress:
  fixes beginner makesProgress :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "beginner person"
    "makesProgress person"
  shows "\<not> (\<forall> p. beginner p \<longrightarrow> \<not> makesProgress p)"
  using assms by blast

lemma growth_of_the_mature_refutes_defining_earthly_maturity_as_the_absence_of_all_progress:
  fixes mature canAdvance :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "mature person"
    "canAdvance person"
  shows "\<not> (\<forall> p. mature p \<longrightarrow> \<not> canAdvance p)"
  using assms by blast

lemma augustines_image_of_birth_nourishment_and_strength_assigns_one_stage_between_origin_and_perfection:
  fixes nextInDescription :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and nascent strengthened mature :: "'s"
  assumes "nextInDescription nascent strengthened"
    "nextInDescription strengthened mature"
  shows "\<exists> s. nextInDescription nascent s \<and> nextInDescription s mature"
  using assms by blast

lemma a_threefold_division_of_roles_can_include_arbitrarily_many_instances_in_its_middle_role:
  fixes category :: "'d \<Rightarrow> 's"
    and middle :: "'s"
    and middleDegree :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. middleDegree d \<longrightarrow> category d = middle"
  shows "\<forall> x y. middleDegree x \<longrightarrow> middleDegree y \<longrightarrow> category x = category y"
  using assms by metis

lemma building_and_keeping_guard_can_coincide_despite_one_concern_having_priority:
  fixes builds guards hasPrincipalGuardingConcern :: "'p \<Rightarrow> bool"
    and worker :: "'p"
  assumes "builds worker \<and> guards worker"
    "hasPrincipalGuardingConcern worker"
  shows "\<not> (\<forall> p. hasPrincipalGuardingConcern p \<longrightarrow> \<not> builds p)"
  using assms by blast

lemma shared_progress_does_not_cancel_the_difference_between_the_principal_concerns_of_beginning_and_maturity:
  fixes chiefCare :: "'s \<Rightarrow> 'c"
    and beginner mature :: "'s"
    and avoidingFall cleaving :: "'c"
  assumes "chiefCare beginner = avoidingFall"
    "chiefCare mature = cleaving"
    "avoidingFall \<noteq> cleaving"
  shows "beginner \<noteq> mature"
  using assms by (rule distinct_principal_concerns_mark_stages_of_charity)

lemma admitting_an_increase_implies_possible_decrease_only_if_the_subject_admits_both_contraries:
  fixes admitsIncrease admitsDecrease :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "admitsIncrease charity"
    "\<forall> h. admitsIncrease h \<longrightarrow> admitsDecrease h"
  shows "admitsDecrease charity"
  using assms by blast

lemma the_converse_of_augustines_account_requires_an_inverse_order_in_both_directions:
  fixes moreCupidity lessCharity :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and first second :: "'s"
  assumes "moreCupidity second first"
    "\<forall> x y. moreCupidity x y \<longrightarrow> lessCharity x y"
  shows "lessCharity second first"
  using assms by blast

lemma the_comparison_of_infusion_and_conservation_depends_on_preserving_the_dispositional_measure_between_them:
  fixes lowerPreparation lowerInitialGift lowerConservedGift :: "'s \<Rightarrow> bool"
    and state :: "'s"
  assumes "lowerPreparation state"
    "\<forall> s. lowerPreparation s \<longrightarrow> lowerInitialGift s"
    "\<forall> s. lowerInitialGift s \<longrightarrow> lowerConservedGift s"
  shows "lowerConservedGift state"
  using assms by blast

lemma the_conclusion_from_the_fire_image_depends_on_the_feature_the_interpretation_transfers:
  fixes remainsInBeing movesDownward :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "remainsInBeing charity"
    "\<forall> h. remainsInBeing h \<longrightarrow> \<not> movesDownward h"
  shows "\<not> movesDownward charity"
  using assms by blast

lemma a_cause_of_increase_does_not_supply_a_cause_of_decrease:
  fixes hasIncreasingCause hasDecreasingCause canDecrease :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "hasIncreasingCause charity"
    "\<not> hasDecreasingCause charity"
    "\<forall> h. canDecrease h \<longrightarrow> hasDecreasingCause h"
  shows "hasIncreasingCause charity \<and> \<not> canDecrease charity"
  using assms by blast

lemma a_disposition_toward_loss_is_distinct_from_abandoning_the_end_in_a_present_choice:
  fixes disposesToLoss withdrawsFromEnd :: "'a \<Rightarrow> bool"
    and venial :: "'a"
  assumes "disposesToLoss venial"
    "\<not> withdrawsFromEnd venial"
  shows "\<not> (\<forall> a. disposesToLoss a \<longrightarrow> withdrawsFromEnd a)"
  using assms by (rule being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease)

lemma sleep_supplies_a_counterexample_to_requiring_a_present_free_act_for_conservation_of_charity:
  fixes sleeping exercisesFreeChoice retainsCharity :: "'p \<Rightarrow> bool"
    and sleeper :: "'p"
  assumes "sleeping sleeper"
    "\<forall> p. sleeping p \<longrightarrow> \<not> exercisesFreeChoice p"
    "retainsCharity sleeper"
  shows "\<not> (\<forall> p. retainsCharity p \<longrightarrow> exercisesFreeChoice p)"
  using assms by blast

lemma the_johannine_objection_requires_applying_immunity_from_sin_to_every_bearer_of_charity_without_qualification:
  fixes hasCharity bornOfGod sins losesCharity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasCharity p \<longrightarrow> bornOfGod p"
    "\<forall> p. bornOfGod p \<longrightarrow> \<not> sins p"
    "\<forall> p. losesCharity p \<longrightarrow> sins p"
  shows "\<forall> p. hasCharity p \<longrightarrow> \<not> losesCharity p"
  using assms by blast

lemma augustines_true_love_objection_requires_desertibility_to_disqualify_the_earlier_love_in_every_sense:
  fixes genuine calledCharity laterAbandoned :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. calledCharity l \<longrightarrow> genuine l"
    "\<forall> l. laterAbandoned l \<longrightarrow> \<not> genuine l"
  shows "\<forall> l. calledCharity l \<longrightarrow> \<not> laterAbandoned l"
  using assms by blast

lemma the_gregorian_objection_needs_to_transfer_constancy_of_loves_purpose_to_every_actual_moment:
  fixes hasCharity nowWorksGreatly nowLosesCharity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasCharity p \<longrightarrow> nowWorksGreatly p"
    "\<forall> p. nowWorksGreatly p \<longrightarrow> \<not> nowLosesCharity p"
  shows "\<forall> p. hasCharity p \<longrightarrow> \<not> nowLosesCharity p"
  using assms by blast

lemma the_motive_objection_requires_an_ongoing_exclusion_of_all_contrary_motives:
  fixes hasCharity findsContraryMotive makesContraryChoice :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasCharity p \<longrightarrow> \<not> findsContraryMotive p"
    "\<forall> p. makesContraryChoice p \<longrightarrow> findsContraryMotive p"
  shows "\<forall> p. hasCharity p \<longrightarrow> \<not> makesContraryChoice p"
  using assms by blast

lemma the_charge_in_revelation_reports_former_charity_and_its_subsequent_abandonment:
  fixes formerlyHadCharity laterLeftIt :: "'p \<Rightarrow> bool"
    and addressee :: "'p"
  assumes "formerlyHadCharity addressee"
    "laterLeftIt addressee"
  shows "\<not> (\<forall> p. formerlyHadCharity p \<longrightarrow> \<not> laterLeftIt p)"
  using assms by blast

lemma immunity_under_the_spirits_actual_preserving_motion_has_a_specified_condition:
  fixes preservingMotion immunity :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and moment :: "'t"
  assumes "preservingMotion person moment"
    "\<forall> p t. preservingMotion p t \<longrightarrow> immunity p t"
  shows "\<exists> t. preservingMotion person t \<and> immunity person t"
  using assms by blast

lemma a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention:
  fixes intendedToContinue laterCeased intendedToCease :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "intendedToContinue person"
    "\<forall> p. intendedToContinue p \<longrightarrow> \<not> intendedToCease p"
    "laterCeased person"
  shows "\<not> (\<forall> p. laterCeased p \<longrightarrow> intendedToCease p)"
  using assms by blast

lemma intending_great_works_is_distinct_from_executing_one_at_every_moment:
  fixes intendsGreatWorks :: "'p \<Rightarrow> bool"
    and performsGreatWork :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and moment :: "'t"
  assumes "intendsGreatWorks person"
    "\<not> performsGreatWork person moment"
  shows "\<not> (\<forall> p. intendsGreatWorks p \<longrightarrow> (\<forall> t. performsGreatWork p t))"
  using assms by blast

lemma loss_of_charity_through_consent_can_be_explained_without_the_act_of_charity_causing_the_contrary_motive:
  fixes charityAct presentMotive consents loses :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "\<not> charityAct episode"
    "presentMotive episode"
    "consents episode"
    "\<forall> a. presentMotive a \<longrightarrow> consents a \<longrightarrow> loses a"
  shows "\<not> charityAct episode \<and> loses episode"
  using assms by blast

lemma a_gradual_fall_in_origens_description_excludes_immediate_loss_only_if_preparation_and_loss_take_the_same_time:
  fixes graduallyPrepared losesInOneAct :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "graduallyPrepared person"
    "\<forall> p. graduallyPrepared p \<longrightarrow> \<not> losesInOneAct p"
  shows "\<not> losesInOneAct person"
  using assms by blast

lemma the_petrine_objection_depends_on_identifying_a_surviving_affection_with_the_uninterrupted_habit_of_charity:
  fixes retainsAffection retainsCharityAfterDenial :: "'p \<Rightarrow> bool"
    and peter :: "'p"
  assumes "retainsAffection peter"
    "\<forall> p. retainsAffection p \<longrightarrow> retainsCharityAfterDenial p"
  shows "retainsCharityAfterDenial peter"
  using assms by blast

lemma the_comparison_with_acquired_virtue_requires_the_same_conditions_of_conservation_for_the_infused_habit:
  fixes persistsAfterAct greaterThanAcquired :: "'h \<Rightarrow> bool"
    and acquired charity :: "'h"
  assumes "persistsAfterAct acquired"
    "greaterThanAcquired charity"
    "\<forall> h. greaterThanAcquired h \<longrightarrow> persistsAfterAct acquired \<longrightarrow> persistsAfterAct h"
  shows "persistsAfterAct charity"
  using assms by blast

lemma an_irregularity_about_a_means_preserves_love_of_the_end_only_if_it_does_not_prefer_a_contrary_end:
  fixes concernsMeans retainsLoveOfEnd mortal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "mortal act \<and> concernsMeans act"
    "\<forall> a. concernsMeans a \<longrightarrow> retainsLoveOfEnd a"
  shows "\<exists> a. mortal a \<and> retainsLoveOfEnd a"
  using assms by blast

lemma persistence_of_faith_and_hope_transfers_to_charity_only_if_all_theological_habits_have_the_same_incompatibilities:
  fixes theological persistsThroughSpecifiedFault :: "'h \<Rightarrow> bool"
    and faith charity :: "'h"
  assumes "theological faith \<and> persistsThroughSpecifiedFault faith"
    "theological charity"
    "\<forall> x y. theological x \<longrightarrow> theological y \<longrightarrow> persistsThroughSpecifiedFault x \<longrightarrow> persistsThroughSpecifiedFault y"
  shows "persistsThroughSpecifiedFault charity"
  using assms by blast

lemma the_wages_of_sin_and_the_promised_life_cannot_both_be_deserved_in_the_same_state_under_the_cited_premises:
  fixes mortalFault hasCharity dueDeath dueLife :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. mortalFault p \<longrightarrow> dueDeath p"
    "\<forall> p. hasCharity p \<longrightarrow> dueLife p"
    "\<forall> p. dueDeath p \<longrightarrow> \<not> dueLife p"
  shows "\<forall> p. mortalFault p \<longrightarrow> \<not> hasCharity p"
  using assms by blast

lemma gradual_preparation_and_decisive_loss_by_a_single_choice_can_both_describe_one_history:
  fixes graduallyPrepared choosesContrary losesThroughChoice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "graduallyPrepared person"
    "choosesContrary person"
    "\<forall> p. choosesContrary p \<longrightarrow> losesThroughChoice p"
  shows "\<exists> p. graduallyPrepared p \<and> losesThroughChoice p"
  using assms by blast

lemma peters_fear_motivated_failure_can_be_distinguished_from_deliberate_contempt_and_followed_by_recovery:
  fixes givesWayToFear directContempt laterRecovers :: "'p \<Rightarrow> bool"
    and peter :: "'p"
  assumes "givesWayToFear peter"
    "\<not> directContempt peter"
    "laterRecovers peter"
  shows "\<exists> p. givesWayToFear p \<and> \<not> directContempt p \<and> laterRecovers p"
  using assms by blast

lemma a_choice_violating_supreme_friendship_through_its_order_of_preference_cannot_leave_that_friendship_intact:
  fixes prefers :: "'p \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and inCharity :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and rival god :: "'g"
  assumes "prefers person rival god"
    "\<forall> p g. inCharity p \<longrightarrow> \<not> prefers p g god"
  shows "\<not> inCharity person"
  using assms by (rule preferring_a_contrary_end_is_incompatible_with_supreme_friendship)

lemma the_loss_of_charity_need_not_remove_every_habit_of_faith_or_hope:
  fixes turnedFromEnd hasCharity hasFaith :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "turnedFromEnd person"
    "hasFaith person"
    "\<forall> p. hasCharity p \<longrightarrow> \<not> turnedFromEnd p"
  shows "hasFaith person \<and> \<not> hasCharity person"
  using assms by blast

end
