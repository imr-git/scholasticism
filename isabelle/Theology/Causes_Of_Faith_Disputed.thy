theory Causes_Of_Faith_Disputed
  imports Subjects_Of_Faith_Disputed Faith_Cause
begin

lemma assigning_every_effect_of_teaching_to_acquisition_would_exclude_infusion:
  fixes generatedThroughInstruction whollyAcquired infused :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "generatedThroughInstruction faith"
    "\<forall> h. generatedThroughInstruction h \<longrightarrow> whollyAcquired h"
    "\<forall> h. whollyAcquired h \<longrightarrow> \<not> infused h"
  shows "\<not> infused faith"
  using assms by blast

lemma outward_hearing_and_seeing_can_describe_the_circumstances_in_which_belief_arises:
  fixes hearsPreaching seesSign persuadedOutwardly :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "hearsPreaching witness"
    "seesSign witness"
    "\<forall> p. hearsPreaching p \<longrightarrow> seesSign p \<longrightarrow> persuadedOutwardly p"
  shows "persuadedOutwardly witness"
  using assms by blast

lemma the_voluntariness_of_belief_entails_unaided_acquisition_only_under_a_further_rule:
  fixes underWill unaidedAcquisition :: "'a \<Rightarrow> bool"
    and belief :: "'a"
  assumes "underWill belief"
    "\<forall> a. underWill a \<longrightarrow> unaidedAcquisition a"
  shows "unaidedAcquisition belief"
  using assms by blast

lemma ephesians_names_divine_gift_as_the_source_of_faith:
  fixes giftOfGod whollyFromSelf :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "giftOfGod faith"
    "\<forall> h. giftOfGod h \<longrightarrow> \<not> whollyFromSelf h"
  shows "giftOfGod faith \<and> \<not> whollyFromSelf faith"
  using assms by blast

lemma the_knowledge_that_supports_exterior_persuasion_is_distinct_from_what_interiorly_moves_assent:
  fixes persuadesExternally movesInternally principalCause :: "'c \<Rightarrow> bool"
    and instruction :: "'c"
  assumes "persuadesExternally instruction"
    "\<not> movesInternally instruction"
    "\<forall> c. principalCause c \<longrightarrow> movesInternally c"
  shows "\<exists> c. persuadesExternally c \<and> \<not> principalCause c"
  using assms by blast

lemma two_reactions_to_one_public_sign_distinguish_external_proposal_from_its_reception:
  fixes seesSign :: "'p \<Rightarrow> 's"
    and assents :: "'p \<Rightarrow> bool"
    and witness other :: "'p"
  assumes "seesSign witness = seesSign other"
    "assents witness \<and> \<not> assents other"
  shows "\<not> (\<forall> x y. seesSign x = seesSign y \<longrightarrow> (assents x \<longleftrightarrow> assents y))"
  using assms by (rule common_proclamation_is_insufficient_to_explain_different_assents)

lemma a_voluntary_supernatural_act_may_still_require_divine_preparation:
  fixes voluntary exceedsNaturalPower requiresGrace :: "'a \<Rightarrow> bool"
    and belief :: "'a"
  assumes "voluntary belief"
    "exceedsNaturalPower belief"
    "\<forall> a. exceedsNaturalPower a \<longrightarrow> requiresGrace a"
  shows "\<exists> a. voluntary a \<and> requiresGrace a"
  using assms by blast

lemma treating_the_perfection_of_every_divine_work_as_unqualified_would_exclude_unformed_faith:
  fixes divineWork completelyPerfect :: "'h \<Rightarrow> bool"
    and unformed :: "'h"
  assumes "\<forall> h. divineWork h \<longrightarrow> completelyPerfect h"
    "\<not> completelyPerfect unformed"
  shows "\<not> divineWork unformed"
  using assms by blast

lemma identifying_lack_of_charity_with_the_specific_deformity_of_sin_would_exclude_divine_origin:
  fixes lacksCharity morallyDeformed divinelyGiven :: "'h \<Rightarrow> bool"
    and habit :: "'h"
  assumes "lacksCharity habit"
    "\<forall> h. lacksCharity h \<longrightarrow> morallyDeformed h"
    "\<forall> h. morallyDeformed h \<longrightarrow> \<not> divinelyGiven h"
  shows "\<not> divinelyGiven habit"
  using assms by blast

lemma an_assumption_that_each_healing_is_total_would_make_every_gift_of_faith_formed:
  fixes givenFaith healedFromUnbelief healedCompletely formed :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "givenFaith recipient"
    "\<forall> p. givenFaith p \<longrightarrow> healedFromUnbelief p"
    "\<forall> p. healedFromUnbelief p \<longrightarrow> healedCompletely p"
    "\<forall> p. healedCompletely p \<longrightarrow> formed p"
  shows "formed recipient"
  using assms by blast

lemma the_gloss_identifies_a_divine_gift_without_charity_as_unformed_faith:
  fixes faith gift hasCharity :: "'h \<Rightarrow> bool"
    and habit :: "'h"
  assumes "faith habit \<and> gift habit"
    "\<not> hasCharity habit"
  shows "\<exists> h. faith h \<and> gift h \<and> \<not> hasCharity h"
  using assms by blast

lemma perfection_sufficient_for_a_habit_of_faith_can_fall_short_of_complete_virtue:
  fixes meetsFaithDefinition fullyVirtuous :: "'h \<Rightarrow> bool"
    and unformed :: "'h"
  assumes "meetsFaithDefinition unformed"
    "\<not> fullyVirtuous unformed"
  shows "\<not> (\<forall> h. meetsFaithDefinition h \<longrightarrow> fullyVirtuous h)"
  using assms by blast

lemma a_good_act_lacking_charitys_formation_need_not_be_morally_deformed_in_its_kind:
  fixes goodInKind formedByCharity intrinsicallyDeformed :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "goodInKind work"
    "\<not> formedByCharity work"
    "\<forall> a. goodInKind a \<longrightarrow> \<not> intrinsicallyDeformed a"
  shows "\<exists> a. \<not> formedByCharity a \<and> \<not> intrinsicallyDeformed a"
  using assms by blast

lemma ceasing_one_wrong_does_not_entail_the_cessation_of_every_other_wrong:
  fixes formerlyCommitted stillCommitted :: "'f \<Rightarrow> bool"
    and unbelief otherFault :: "'f"
  assumes "formerlyCommitted unbelief"
    "\<not> stillCommitted unbelief"
    "stillCommitted otherFault"
  shows "(\<exists> f. formerlyCommitted f \<and> \<not> stillCommitted f) \<and> \<not> (\<forall> f. \<not> stillCommitted f)"
  using assms by blast

end
