theory The_Craft_Of_Making_And_The_Moral_Choice_Of_A_Work_Disputed
  imports Prophetic_Vocation_An_Unused_Capacity_And_The_Distinction_Of_Two_Kinds_Of_Fear_Disputed
begin

lemma aristotles_liberal_person_who_performs_no_magnificent_work_is_a_counterexample_to_the_connection_of_acts:
  fixes liberal performsMagnificentWork :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "liberal person"
    "\<not> performsMagnificentWork person"
  shows "\<not> (\<forall> p. liberal p \<longrightarrow> performsMagnificentWork p)"
  by (rule the_connection_of_habits_does_not_yield_universal_actual_performance_of_great_works[where person=person and virtuous=liberal and undertakesGreatWorks=performsMagnificentWork]) (use assms in auto)+

lemma exceeding_an_ordinary_scale_of_work_would_exceed_the_mean_only_under_an_absolute_measure:
  fixes size usual due :: "nat"
  assumes "usual < size"
    "due = usual"
  shows "due < size"
  using assms by arith

lemma a_judgment_against_magnificence_from_self_care_needs_every_form_of_self_care_to_include_personal_lavishness:
  fixes doesNotSpendLavishlyOnSelf providesForSelf :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "doesNotSpendLavishlyOnSelf person"
    "\<forall> p. providesForSelf p \<longrightarrow> \<not> doesNotSpendLavishlyOnSelf p"
  shows "\<not> providesForSelf person"
  using assms by blast

lemma possession_of_craft_can_be_tested_by_the_work_without_deciding_the_moral_disposition_of_the_maker:
  fixes workOf :: "'p \<Rightarrow> 'w"
    and quality :: "'w \<Rightarrow> 's"
    and assessment :: "'p \<Rightarrow> 's"
    and p q :: "'p"
  assumes "\<forall> x. assessment x = quality (workOf x)"
    "quality (workOf p) = quality (workOf q)"
  shows "assessment p = assessment q"
  by (rule craft_is_assessed_by_the_work[where p=p and q=q and workOf=workOf and quality=quality and craftAssessment=assessment]) (use assms in auto)+

lemma the_psalmists_divine_attribution_enters_the_argument_through_a_principle_of_human_participation:
  fixes ascribedToPower :: "'d \<Rightarrow> bool"
    and participates :: "'h \<Rightarrow> 'd \<Rightarrow> bool"
    and humanVirtue :: "'h \<Rightarrow> bool"
    and divineGreatness :: "'d"
    and humanExcellence :: "'h"
  assumes "ascribedToPower divineGreatness"
    "participates humanExcellence divineGreatness"
    "\<forall> h d. ascribedToPower d \<longrightarrow> participates h d \<longrightarrow> humanVirtue h"
  shows "humanVirtue humanExcellence"
  using assms by blast

lemma the_connection_of_liberality_and_magnificence_can_hold_even_when_external_means_for_its_exercise_are_lacking:
  fixes hasPerfect rightEnd :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent hasMeans :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and liberality magnificence :: "'v"
  assumes "hasPerfect person liberality"
    "\<forall> x v. hasPerfect x v \<longrightarrow> prudent x"
    "\<forall> x. prudent x \<longrightarrow> (\<forall> v. rightEnd x v)"
    "\<forall> x v. prudent x \<longrightarrow> rightEnd x v \<longrightarrow> hasPerfect x v"
    "\<not> hasMeans person"
  shows "hasPerfect person magnificence \<and> \<not> hasMeans person"
  by (rule the_connection_of_habits_through_prudence_is_compatible_with_the_absence_of_a_present_occasion_for_magnanimity[where person=person and knownVirtue=liberality and magnanimity=magnificence and hasPerfect=hasPerfect and rightEnd=rightEnd and prudent=prudent and hasOccasion=hasMeans]) (use assms in auto)+

lemma a_large_expenditure_can_fulfil_the_rational_mean_when_it_equals_what_the_work_calls_for:
  fixes amount due ordinary :: "nat"
  assumes "ordinary < amount"
    "amount = due"
  shows "ordinary < amount \<and> (\<not> amount < due \<and> \<not> due < amount)"
  by (rule a_great_claim_can_remain_at_the_rational_mean_if_it_equals_what_is_due[where claim=amount and due=due and threshold=ordinary]) (use assms in auto)+

lemma care_for_ones_own_household_can_be_a_fitting_case_of_magnificence_when_the_occasion_has_due_greatness:
  fixes personal hasDueGreatness fitsMagnificence :: "'a \<Rightarrow> bool"
    and housing :: "'a"
  assumes "personal housing"
    "hasDueGreatness housing"
    "\<forall> a. hasDueGreatness a \<longrightarrow> fitsMagnificence a"
  shows "\<not> (\<forall> a. personal a \<longrightarrow> \<not> fitsMagnificence a)"
  using assms by blast

lemma technical_skill_can_be_present_without_the_right_appetite_that_governs_its_magnificent_use:
  fixes craft rightAppetite choosesRightUse :: "'p \<Rightarrow> bool"
    and artisan :: "'p"
  assumes "craft artisan"
    "\<not> rightAppetite artisan"
    "\<forall> p. choosesRightUse p \<longrightarrow> rightAppetite p"
  shows "craft artisan \<and> \<not> choosesRightUse artisan"
  by (rule art_and_prudence_require_different_dispositions[where artisan=artisan and craft=craft and rightAppetite=rightAppetite and prudent=choosesRightUse]) (use assms in auto)+

lemma a_great_work_of_temperance_shows_that_greatness_of_action_is_wider_than_external_making:
  fixes greatAction hasProduct technicalMaking :: "'a \<Rightarrow> bool"
    and temperateChoice :: "'a"
  assumes "greatAction temperateChoice"
    "\<not> hasProduct temperateChoice"
    "\<forall> a. technicalMaking a \<longrightarrow> hasProduct a"
  shows "\<exists> a. greatAction a \<and> \<not> technicalMaking a"
  by (rule making_in_the_technical_sense_has_a_narrower_extension_than_action_in_general[where contemplation=temperateChoice and greatAction=greatAction and externalProduct=hasProduct and technicalMaking=technicalMaking]) (use assms in auto)+

lemma sharing_an_intention_toward_greatness_identifies_two_virtues_only_if_the_common_description_is_sufficient_for_identity:
  fixes aimsAtGreat :: "'v \<Rightarrow> bool"
    and magnanimity magnificence :: "'v"
  assumes "aimsAtGreat magnanimity"
    "aimsAtGreat magnificence"
    "\<forall> v w. aimsAtGreat v \<longrightarrow> aimsAtGreat w \<longrightarrow> v = w"
  shows "magnanimity = magnificence"
  using assms by blast

lemma the_scriptural_association_of_magnificence_with_holiness_requires_more_than_an_order_of_one_to_the_other_to_establish_identity:
  fixes joined :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and magnificence holiness religion :: "'v"
  assumes "joined magnificence holiness"
    "\<forall> v w. joined v w \<longrightarrow> v = w"
    "holiness = religion"
  shows "magnificence = religion"
  using assms by blast

lemma aristotles_enumeration_as_a_special_virtue_applies_to_a_determinate_excellence_in_the_produced_work:
  fixes rankedSeparately hasSpecialObject countedSpecial :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "rankedSeparately magnificence"
    "hasSpecialObject magnificence"
    "\<forall> v. rankedSeparately v \<longrightarrow> hasSpecialObject v \<longrightarrow> countedSpecial v"
  shows "countedSpecial magnificence"
  using assms by blast

lemma an_excellent_immanent_act_can_be_great_in_its_kind_without_being_a_great_artifact:
  fixes greatInKind externalProduct technicalMaking :: "'a \<Rightarrow> bool"
    and immanentAct :: "'a"
  assumes "greatInKind immanentAct"
    "\<not> externalProduct immanentAct"
    "\<forall> a. technicalMaking a \<longrightarrow> externalProduct a"
  shows "\<not> (\<forall> a. greatInKind a \<longrightarrow> technicalMaking a)"
  using assms by blast

lemma ciceros_planning_and_execution_of_a_great_work_fit_magnificence_under_the_more_specific_description:
  fixes aimsAtGreat plansExternalWork executesWork :: "'a \<Rightarrow> bool"
    and contemplation project :: "'a"
  assumes "aimsAtGreat contemplation \<and> \<not> plansExternalWork contemplation"
    "plansExternalWork project"
    "executesWork project"
  shows "\<not> (\<forall> a. aimsAtGreat a \<longrightarrow> plansExternalWork a) \<and> (\<exists> a. plansExternalWork a \<and> executesWork a)"
  using assms by blast

lemma a_magnificent_work_ordered_to_divine_honor_can_serve_religion_through_its_end:
  fixes immediatelyHonors indirectlyServes :: "'v \<Rightarrow> bool"
    and higherInOrder :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and religion magnificence :: "'v"
  assumes "immediatelyHonors religion"
    "indirectlyServes magnificence"
    "\<forall> v w. immediatelyHonors v \<longrightarrow> indirectlyServes w \<longrightarrow> higherInOrder v w"
  shows "higherInOrder religion magnificence"
  by (rule the_immediate_order_to_divine_honor_explains_religions_rank_among_moral_virtues[where worship=religion and other=magnificence and immediatelyHonors=immediatelyHonors and indirectlyServes=indirectlyServes and higherInOrder=higherInOrder]) (use assms in auto)+

end
