theory The_Fasts_Of_Isaiah_Daniel_And_Joel_And_Their_Proximate_Matter_Disputed
  imports The_Physical_Description_Of_Abstinence_Its_Moral_Measure_And_The_Connection_Of_Virtues_Disputed
begin

lemma the_fast_rejected_in_isaiah_defeats_the_claim_that_every_act_matching_that_description_is_virtuous:
  fixes fast accepted virtuous :: "'a \<Rightarrow> bool"
    and observance :: "'a"
  assumes "fast observance \<and> \<not> accepted observance"
    "\<forall> a. virtuous a \<longrightarrow> accepted a"
  shows "\<not> (\<forall> a. fast a \<longrightarrow> virtuous a)"
  using assms by blast

lemma lowering_an_amount_from_a_usual_level_does_not_of_itself_prove_departure_from_virtues_mean: "\<exists>(before::nat) after due. after < before \<and> after = due \<and> \<not> after < due"
  by (rule direction_toward_less_can_terminate_at_the_rational_mean)

lemma a_persons_merely_not_having_eaten_before_a_meal_is_insufficient_to_attribute_a_deliberate_act_of_virtue:
  fixes hasNotEaten deliberatelyFasts :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasNotEaten person"
    "\<not> deliberatelyFasts person"
  shows "\<not> (\<forall> p. hasNotEaten p \<longrightarrow> deliberatelyFasts p)"
  using assms by blast

lemma a_fast_undertaken_for_contemplation_can_illustrate_the_rational_order_presupposed_by_the_pauline_virtue_list:
  fixes forContemplation orderedToGood virtuousUse :: "'a \<Rightarrow> bool"
    and fast :: "'a"
  assumes "forContemplation fast"
    "\<forall> a. forContemplation a \<longrightarrow> orderedToGood a"
    "\<forall> a. orderedToGood a \<longrightarrow> virtuousUse a"
  shows "virtuousUse fast"
  by (rule an_act_of_fasting_can_be_ordered_to_a_morally_good_end[where fast=fast and undertakenForContemplation=forContemplation and rationallyForDueGood=orderedToGood and virtuousInThisUse=virtuousUse]) (use assms in auto)+

lemma isaiahs_fast_accompanied_by_quarreling_can_have_a_fitting_object_while_failing_a_required_circumstance:
  fixes fittingKind fullyGood :: "'a \<Rightarrow> bool"
    and required present :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and fast :: "'a"
    and peace :: "'c"
  assumes "fittingKind fast"
    "required fast peace"
    "\<not> present fast peace"
    "\<forall> a c. fullyGood a \<longrightarrow> required a c \<longrightarrow> present a c"
  shows "fittingKind fast \<and> \<not> fullyGood fast"
  by (rule circumstance_can_spoil_an_objectively_fitting_act[where a=fast and missing=peace and fittingObject=fittingKind and entirelyGood=fullyGood and required=required and observed=present]) (use assms in auto)+

lemma a_practice_that_prevents_due_work_fails_a_condition_of_the_rational_measure_in_jeromes_argument:
  fixes preventsDueWork retainsCapacity reasonableObservance :: "'a \<Rightarrow> bool"
    and proposed :: "'a"
  assumes "preventsDueWork proposed"
    "\<forall> a. preventsDueWork a \<longrightarrow> \<not> retainsCapacity a"
    "\<forall> a. reasonableObservance a \<longrightarrow> retainsCapacity a"
  shows "\<not> reasonableObservance proposed"
  using assms by blast

lemma the_natural_state_of_not_having_eaten_can_coincide_with_or_without_a_deliberate_purpose:
  fixes hasEaten hasPurpose :: "'p \<Rightarrow> bool"
    and intending incidentally :: "'p"
  assumes "\<not> hasEaten intending \<and> hasPurpose intending"
    "\<not> hasEaten incidentally \<and> \<not> hasPurpose incidentally"
  shows "(\<exists> p. \<not> hasEaten p \<and> hasPurpose p) \<and> (\<exists> p. \<not> hasEaten p \<and> \<not> hasPurpose p)"
  using assms by blast

lemma jeromes_extended_use_of_fasting_for_turning_from_every_sin_does_not_fix_the_proper_matter_of_the_term:
  fixes calledFasting moderatesFood :: "'a \<Rightarrow> bool"
    and otherPractice :: "'a"
  assumes "calledFasting otherPractice"
    "\<not> moderatesFood otherPractice"
  shows "\<not> (\<forall> a. calledFasting a \<longrightarrow> moderatesFood a)"
  using assms by blast

lemma gregorys_comparison_of_lent_to_a_tithe_identifies_a_religious_end_without_erasing_the_proximate_matter:
  fixes measuresFood actOfAbstinence offeredToGod :: "'a \<Rightarrow> bool"
    and observance :: "'a"
  assumes "measuresFood observance"
    "offeredToGod observance"
    "\<forall> a. measuresFood a \<longrightarrow> actOfAbstinence a"
  shows "actOfAbstinence observance \<and> offeredToGod observance"
  by (rule fasting_is_attributed_to_abstinence_by_its_proximate_matter[where fast=observance and measuresFood=measuresFood and actOfAbstinence=actOfAbstinence and servesFurtherEnd=offeredToGod]) (use assms in auto)+

lemma the_presence_of_difficulty_assigns_a_fast_to_fortitude_only_if_every_difficulty_is_its_proper_matter:
  fixes difficult properToFortitude :: "'a \<Rightarrow> bool"
    and fast :: "'a"
  assumes "difficult fast"
    "\<forall> a. difficult a \<longrightarrow> properToFortitude a"
  shows "properToFortitude fast"
  using assms by blast

lemma isidores_description_in_terms_of_food_places_the_proper_act_under_the_habit_regulating_its_matter:
  fixes regulates :: "'a \<Rightarrow> 'm \<Rightarrow> bool"
    and properToAbstinence :: "'a \<Rightarrow> bool"
    and fast :: "'a"
    and food :: "'m"
  assumes "regulates fast food"
    "\<forall> a. regulates a food \<longrightarrow> properToAbstinence a"
  shows "properToAbstinence fast"
  using assms by blast

lemma jeromes_extended_sense_and_the_moral_integrity_required_of_a_fast_allow_two_readings_of_his_admonition:
  fixes fitting fullyGood :: "'a \<Rightarrow> bool"
    and required hasCircumstance :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and literalFast :: "'a"
    and dueCircumstance :: "'c"
  assumes "fitting literalFast"
    "required literalFast dueCircumstance"
    "\<not> hasCircumstance literalFast dueCircumstance"
    "\<forall> a c. fullyGood a \<longrightarrow> required a c \<longrightarrow> hasCircumstance a c"
  shows "fitting literalFast \<and> \<not> fullyGood literalFast"
  by (rule isaiahs_fast_accompanied_by_quarreling_can_have_a_fitting_object_while_failing_a_required_circumstance[where fast=literalFast and peace=dueCircumstance and fittingKind=fitting and fullyGood=fullyGood and required=required and present=hasCircumstance]) (use assms in auto)+

lemma an_act_immediately_governed_by_abstinence_can_concurrently_serve_the_ends_of_worship_and_chastity:
  fixes measuresFood abstinence worship chastity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "measuresFood act"
    "worship act \<and> chastity act"
    "\<forall> a. measuresFood a \<longrightarrow> abstinence a"
  shows "abstinence act \<and> (worship act \<and> chastity act)"
  by (rule fasting_is_attributed_to_abstinence_by_its_proximate_matter[where fast=act and measuresFood=measuresFood and actOfAbstinence=abstinence and servesFurtherEnd="\<lambda>a. worship a \<and> chastity a"]) (use assms in auto)+

lemma a_difficulty_about_the_absence_of_tactile_pleasure_need_not_be_a_difficulty_about_an_imminent_danger_to_life:
  fixes difficultyOfDesire dangerToLife properToFortitude :: "'a \<Rightarrow> bool"
    and discomfort :: "'a"
  assumes "difficultyOfDesire discomfort"
    "\<not> dangerToLife discomfort"
    "\<forall> a. properToFortitude a \<longrightarrow> dangerToLife a"
  shows "\<exists> a. difficultyOfDesire a \<and> \<not> properToFortitude a"
  using assms by blast

end
