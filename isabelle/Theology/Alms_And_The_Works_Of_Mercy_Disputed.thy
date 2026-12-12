theory Alms_And_The_Works_Of_Mercy_Disputed
  imports Beneficence_And_Its_Circumstances_Disputed Charity_And_Alms
begin

lemma pauls_distribution_of_all_ones_goods_is_a_possible_outward_act_without_charity:
  fixes distributesToPoor hasCharity :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "distributesToPoor giver"
    "\<not> hasCharity giver"
  shows "\<not> (\<forall> p. distributesToPoor p \<longrightarrow> hasCharity p)"
  using assms by blast

lemma daniels_treatment_of_alms_as_satisfaction_supports_an_attribution_to_justice:
  fixes satisfactory orderedToJustice :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "satisfactory gift"
    "\<forall> a. satisfactory a \<longrightarrow> orderedToJustice a"
  shows "orderedToJustice gift"
  using assms by blast

lemma hebrews_description_of_sharing_as_sacrifice_assigns_an_aspect_of_the_act_to_worship:
  fixes offeredAsSacrifice pertainsToWorship :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "offeredAsSacrifice gift"
    "\<forall> a. offeredAsSacrifice a \<longrightarrow> pertainsToWorship a"
  shows "pertainsToWorship gift"
  using assms by blast

lemma giving_for_the_good_meets_the_aristotelian_condition_for_liberality_proposed_in_the_objection:
  fixes givesForGood actOfLiberality :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "givesForGood alms"
    "\<forall> a. givesForGood a \<longrightarrow> actOfLiberality a"
  shows "actOfLiberality alms"
  using assms by blast

lemma first_johns_case_of_available_goods_and_an_unhelped_brother_tests_the_claim_of_charity:
  fixes hasGoods seesNeed closesHeart hasCharity :: "'p \<Rightarrow> bool"
    and observer :: "'p"
  assumes "hasGoods observer \<and> seesNeed observer"
    "closesHeart observer"
    "\<forall> p. hasCharity p \<longrightarrow> hasGoods p \<longrightarrow> seesNeed p \<longrightarrow> \<not> closesHeart p"
  shows "\<not> hasCharity observer"
  using assms by blast

lemma the_material_act_of_giving_can_lack_the_motive_required_of_the_formal_act_of_charity:
  fixes outwardGift formalAlms rightMotive :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "outwardGift gift"
    "\<not> rightMotive gift"
    "\<forall> a. formalAlms a \<longrightarrow> rightMotive a"
  shows "\<exists> a. outwardGift a \<and> \<not> formalAlms a"
  using assms by blast

lemma an_act_elicited_by_mercy_can_be_directed_to_satisfaction_by_another_virtue:
  fixes elicitedBy commandedBy :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and directedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and commandsEnd :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and alms :: "'a"
    and mercy justice :: "'h"
    and satisfaction :: "'e"
  assumes "elicitedBy alms mercy"
    "directedTo alms satisfaction"
    "commandsEnd justice satisfaction"
    "\<forall> a v e. directedTo a e \<longrightarrow> commandsEnd v e \<longrightarrow> commandedBy a v"
  shows "elicitedBy alms mercy \<and> commandedBy alms justice"
  using assms by blast

lemma the_same_act_can_be_offered_to_god_and_immediately_motivated_by_relief_of_need:
  fixes offeredToGod directlyRelievesNeed actOfWorship :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "offeredToGod alms"
    "directlyRelievesNeed alms"
    "\<forall> a. offeredToGod a \<longrightarrow> actOfWorship a"
  shows "actOfWorship alms \<and> directlyRelievesNeed alms"
  using assms by blast

lemma liberality_can_remove_an_obstacle_to_giving_without_supplying_the_need_that_moves_mercy:
  fixes liberal excessivelyAttached :: "'p \<Rightarrow> bool"
    and relievesNeed :: "'a \<Rightarrow> bool"
    and giver :: "'p"
    and gift :: "'a"
  assumes "liberal giver"
    "\<forall> p. liberal p \<longrightarrow> \<not> excessivelyAttached p"
    "relievesNeed gift"
  shows "\<not> excessivelyAttached giver \<and> relievesNeed gift"
  using assms by blast

lemma the_objection_to_burial_assumes_that_bodily_assistance_requires_a_present_sensation_in_the_recipient:
  fixes sensibleBenefit countsAsAlms :: "'w \<Rightarrow> bool"
    and burial :: "'w"
  assumes "\<not> sensibleBenefit burial"
    "\<forall> w. countsAsAlms w \<longrightarrow> sensibleBenefit w"
  shows "\<not> countsAsAlms burial"
  using assms by blast

lemma a_human_need_without_any_listed_remedy_would_refute_the_claim_that_the_list_covers_the_needs:
  fixes need :: "'n \<Rightarrow> bool"
    and listed :: "'w \<Rightarrow> bool"
    and relieves :: "'w \<Rightarrow> 'n \<Rightarrow> bool"
    and impairment :: "'n"
  assumes "need impairment"
    "\<forall> w. listed w \<longrightarrow> \<not> relieves w impairment"
  shows "\<not> (\<forall> n. need n \<longrightarrow> (\<exists> w. listed w \<and> relieves w n))"
  using assms by blast

lemma correction_would_be_excluded_from_alms_if_the_severity_of_its_execution_excluded_a_merciful_motive:
  fixes severe merciful countsAsAlms :: "'w \<Rightarrow> bool"
    and correction :: "'w"
  assumes "severe correction"
    "\<forall> w. severe w \<longrightarrow> \<not> merciful w"
    "\<forall> w. countsAsAlms w \<longrightarrow> merciful w"
  shows "\<not> countsAsAlms correction"
  using assms by blast

lemma treating_every_gap_in_knowledge_as_an_obligation_to_teach_produces_the_objectors_unbounded_requirement:
  fixes knows :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and mustTeach :: "'p \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> bool"
    and teacher learner :: "'p"
    and topic :: "'k"
  assumes "knows teacher topic \<and> \<not> knows learner topic"
    "\<forall> t l x. knows t x \<longrightarrow> \<not> knows l x \<longrightarrow> mustTeach t l x"
  shows "mustTeach teacher learner topic"
  using assms by blast

lemma gregorys_case_of_advocacy_for_the_poor_extends_help_beyond_the_transfer_of_money:
  fixes hasAccess canIntercede obligatedToSpeak wealthy :: "'p \<Rightarrow> bool"
    and advocate :: "'p"
  assumes "hasAccess advocate"
    "\<forall> p. hasAccess p \<longrightarrow> canIntercede p"
    "\<forall> p. canIntercede p \<longrightarrow> obligatedToSpeak p"
    "\<not> wealthy advocate"
  shows "\<exists> p. obligatedToSpeak p \<and> \<not> wealthy p"
  using assms by blast

lemma burial_can_preserve_remembrance_or_honor_without_giving_the_dead_a_present_sensation:
  fixes preservesHonor sensibleRelief charitableWork :: "'a \<Rightarrow> bool"
    and burial :: "'a"
  assumes "preservesHonor burial"
    "\<not> sensibleRelief burial"
    "\<forall> a. preservesHonor a \<longrightarrow> charitableWork a"
  shows "\<exists> a. charitableWork a \<and> \<not> sensibleRelief a"
  using assms by blast

datatype alms_work = WorkFeed | WorkGiveDrink | WorkClothe | WorkOfferShelter | WorkVisitSick | WorkRedeemCaptives | WorkBuryDead | WorkTeach | WorkCounsel | WorkConsole | WorkCorrect | WorkForgive | WorkBearBurdens | WorkPray

datatype alms_need = NeedHunger | NeedThirst | NeedLackOfClothing | NeedLackOfShelter | NeedSickness | NeedCaptivity | NeedUnburiedDead | NeedIgnorance | NeedUncertainty | NeedSorrow | NeedFault | NeedOffenseReceived | NeedBurden | NeedNeedOfDivineAid | NeedBlindness | NeedLameness | NeedOppression

fun fitting_alms_work :: "alms_need \<Rightarrow> alms_work" where
  "fitting_alms_work NeedHunger = WorkFeed" |
  "fitting_alms_work NeedThirst = WorkGiveDrink" |
  "fitting_alms_work NeedLackOfClothing = WorkClothe" |
  "fitting_alms_work NeedLackOfShelter = WorkOfferShelter" |
  "fitting_alms_work NeedSickness = WorkVisitSick" |
  "fitting_alms_work NeedCaptivity = WorkRedeemCaptives" |
  "fitting_alms_work NeedUnburiedDead = WorkBuryDead" |
  "fitting_alms_work NeedIgnorance = WorkTeach" |
  "fitting_alms_work NeedUncertainty = WorkCounsel" |
  "fitting_alms_work NeedSorrow = WorkConsole" |
  "fitting_alms_work NeedFault = WorkCorrect" |
  "fitting_alms_work NeedOffenseReceived = WorkForgive" |
  "fitting_alms_work NeedBurden = WorkBearBurdens" |
  "fitting_alms_work NeedNeedOfDivineAid = WorkPray" |
  "fitting_alms_work NeedBlindness = WorkVisitSick" |
  "fitting_alms_work NeedLameness = WorkVisitSick" |
  "fitting_alms_work NeedOppression = WorkRedeemCaptives"

fun representative_alms_need :: "alms_work \<Rightarrow> alms_need" where
  "representative_alms_need WorkFeed = NeedHunger" |
  "representative_alms_need WorkGiveDrink = NeedThirst" |
  "representative_alms_need WorkClothe = NeedLackOfClothing" |
  "representative_alms_need WorkOfferShelter = NeedLackOfShelter" |
  "representative_alms_need WorkVisitSick = NeedSickness" |
  "representative_alms_need WorkRedeemCaptives = NeedCaptivity" |
  "representative_alms_need WorkBuryDead = NeedUnburiedDead" |
  "representative_alms_need WorkTeach = NeedIgnorance" |
  "representative_alms_need WorkCounsel = NeedUncertainty" |
  "representative_alms_need WorkConsole = NeedSorrow" |
  "representative_alms_need WorkCorrect = NeedFault" |
  "representative_alms_need WorkForgive = NeedOffenseReceived" |
  "representative_alms_need WorkBearBurdens = NeedBurden" |
  "representative_alms_need WorkPray = NeedNeedOfDivineAid"

lemma additional_examples_of_need_fall_under_listed_works_without_exhausting_their_instances:
  "(\<forall>w. fitting_alms_work (representative_alms_need w) = w) \<and>
   fitting_alms_work NeedBlindness = fitting_alms_work NeedSickness \<and>
   fitting_alms_work NeedLameness = fitting_alms_work NeedSickness \<and>
   fitting_alms_work NeedOppression = fitting_alms_work NeedCaptivity"
proof -
  have "\<And>w. fitting_alms_work (representative_alms_need w) = w"
    by (case_tac w) simp_all
  then show ?thesis by simp
qed

lemma a_correction_can_be_severe_in_execution_and_merciful_in_its_purpose:
  fixes severe intendsRecovery mercifulInPurpose :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "severe correction"
    "intendsRecovery correction"
    "\<forall> a. intendsRecovery a \<longrightarrow> mercifulInPurpose a"
  shows "\<exists> a. severe a \<and> mercifulInPurpose a"
  using assms by blast

lemma the_need_for_teaching_depends_on_what_the_person_ought_to_know_and_the_fitness_of_the_occasion:
  fixes ignorant oughtToKnow fittingOccasion shouldTeach :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and learner :: "'p"
    and topic :: "'k"
  assumes "ignorant learner topic"
    "oughtToKnow learner topic"
    "fittingOccasion learner topic"
    "\<forall> p k. ignorant p k \<longrightarrow> oughtToKnow p k \<longrightarrow> fittingOccasion p k \<longrightarrow> shouldTeach p k"
  shows "shouldTeach learner topic"
  using assms by blast

lemma judging_the_two_works_by_need_alone_gives_the_objectors_priority_for_bodily_relief:
  fixes greaterNeed higherPraise :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and bodily spiritual :: "'w"
  assumes "greaterNeed bodily spiritual"
    "\<forall> a b. greaterNeed a b \<longrightarrow> higherPraise a b"
  shows "higherPraise bodily spiritual"
  using assms by blast

lemma the_objection_from_recompense_counts_the_teachers_own_gain_as_if_every_such_gain_diminished_merit:
  fixes benefitsGiver diminishedMerit :: "'w \<Rightarrow> bool"
    and teaching prayer :: "'w"
  assumes "benefitsGiver teaching \<and> benefitsGiver prayer"
    "\<forall> w. benefitsGiver w \<longrightarrow> diminishedMerit w"
  shows "diminishedMerit teaching \<and> diminishedMerit prayer"
  using assms by blast

lemma a_recipients_greater_delight_in_material_help_yields_priority_only_under_a_recipient_satisfaction_test:
  fixes pleasesMore higher :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and bodily spiritual :: "'w"
  assumes "pleasesMore bodily spiritual"
    "\<forall> a b. pleasesMore a b \<longrightarrow> higher a b"
  shows "higher bodily spiritual"
  using assms by blast

lemma augustines_refusal_of_an_unjust_request_can_still_supply_a_better_gift_through_instruction:
  fixes refusesRequest explainsJustice helps :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "refusesRequest response"
    "explainsJustice response"
    "\<forall> a. explainsJustice a \<longrightarrow> helps a"
  shows "\<exists> a. refusesRequest a \<and> helps a"
  using assms by blast

lemma a_comparison_ceteris_paribus_by_need_cannot_settle_cases_in_which_the_kind_of_good_also_differs:
  fixes greaterNeed sameOtherFactors priority :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and bodily spiritual :: "'w"
  assumes "greaterNeed bodily spiritual"
    "\<forall> a b. greaterNeed a b \<longrightarrow> sameOtherFactors a b \<longrightarrow> priority a b"
    "\<not> priority bodily spiritual"
  shows "\<not> sameOtherFactors bodily spiritual"
  using assms by blast

lemma an_unintended_return_can_accompany_a_gift_without_the_loss_of_merit_due_to_a_sought_reward:
  fixes bringsReturn intendsReturn reducedByReturn :: "'a \<Rightarrow> bool"
    and teaching :: "'a"
  assumes "bringsReturn teaching"
    "\<not> intendsReturn teaching"
    "\<forall> a. reducedByReturn a \<longrightarrow> intendsReturn a"
  shows "bringsReturn teaching \<and> \<not> reducedByReturn teaching"
  using assms by blast

lemma the_recipient_can_prefer_a_gift_that_a_rightly_ordered_will_would_rank_lower:
  fixes desiredBefore reasonableBefore :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and a b :: "'w"
  assumes "desiredBefore a b"
    "reasonableBefore b a"
    "\<forall> x y. reasonableBefore x y \<longrightarrow> \<not> reasonableBefore y x"
  shows "\<not> (\<forall> x y. desiredBefore x y \<longrightarrow> reasonableBefore x y)"
  using assms by blast

end
