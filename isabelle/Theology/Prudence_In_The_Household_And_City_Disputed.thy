theory Prudence_In_The_Household_And_City_Disputed
  imports Prudence_As_Virtue_And_Command_Disputed
begin

lemma taking_all_unrest_as_exclusively_appetitive_excludes_it_from_a_rational_habit:
  fixes restless exclusivelyAppetitive prudential :: "'a \<Rightarrow> bool"
    and concern :: "'a"
  assumes "restless concern"
    "\<forall> a. restless a \<longrightarrow> exclusivelyAppetitive a"
    "\<forall> a. prudential a \<longrightarrow> \<not> exclusivelyAppetitive a"
  shows "\<not> prudential concern"
  using assms by blast

lemma the_objection_from_samuels_reassurance_assumes_the_same_certainty_applies_in_every_practical_matter:
  fixes settled prudentJudgment solicitude :: "'c \<Rightarrow> bool"
    and practicalCase :: "'c"
  assumes "prudentJudgment practicalCase"
    "\<forall> c. prudentJudgment c \<longrightarrow> settled c"
    "\<forall> c. settled c \<longrightarrow> \<not> solicitude c"
  shows "\<not> solicitude practicalCase"
  using assms by blast

lemma the_objection_from_magnanimity_treats_composure_and_every_kind_of_concern_as_opposites:
  fixes magnanimous prudent concerned :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "magnanimous person \<and> prudent person"
    "\<forall> p. magnanimous p \<longrightarrow> \<not> concerned p"
  shows "\<not> (\<forall> p. prudent p \<longrightarrow> concerned p)"
  using assms by blast

lemma the_exhortation_to_vigilance_in_prayer_connects_an_exercise_of_prudence_with_solicitude:
  fixes prudent vigilant solicitude :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "prudent prayer \<and> vigilant prayer"
    "\<forall> a. vigilant a \<longrightarrow> solicitude a"
  shows "\<exists> a. prudent a \<and> solicitude a"
  using assms by blast

lemma motion_from_appetite_and_its_direction_by_reason_can_belong_to_one_act_of_solicitude:
  fixes movedFromAppetite directedByReason solicitude :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "movedFromAppetite act"
    "directedByReason act"
    "\<forall> a. movedFromAppetite a \<longrightarrow> directedByReason a \<longrightarrow> solicitude a"
  shows "movedFromAppetite act \<and> directedByReason act \<and> solicitude act"
  using assms by blast

lemma an_unsettled_contingency_can_leave_scope_for_solicitude_despite_the_evidence_available_to_practical_judgment:
  fixes evidence :: "'c \<Rightarrow> 'e"
    and occurs :: "'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "evidence first = evidence second"
    "occurs first \<and> \<not> occurs second"
  shows "\<not> (\<forall> x y. evidence x = evidence y \<longrightarrow> (occurs x \<longleftrightarrow> occurs y))"
  using assms by blast

lemma the_earlier_account_of_fear_distinguishes_its_motive_to_seek_counsel_from_the_effect_of_exaggerating_the_danger:
  fixes fears regardsAsGrave seeksAdvice exaggerates judgesAccurately :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "fears person"
    "\<forall> x. fears x \<longrightarrow> regardsAsGrave x"
    "\<forall> x. regardsAsGrave x \<longrightarrow> seeksAdvice x"
    "exaggerates person"
    "\<forall> x. exaggerates x \<longrightarrow> \<not> judgesAccurately x"
  shows "seeksAdvice person \<and> \<not> judgesAccurately person"
  using assms by (rule seeking_counsel_and_judging_well)

lemma excluding_prudence_from_the_common_good_requires_treating_justices_relation_to_it_as_exclusive:
  fixes relatesToCommonGood :: "'h \<Rightarrow> bool"
    and justice prudence :: "'h"
  assumes "\<forall> h. relatesToCommonGood h \<longrightarrow> h = justice"
    "prudence \<noteq> justice"
  shows "\<not> relatesToCommonGood prudence"
  using assms by blast

lemma a_case_of_neglecting_private_affairs_supports_the_objection_only_under_the_assumed_private_good_condition:
  fixes seeksCommon attendsPrivate prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "seeksCommon person \<and> \<not> attendsPrivate person"
    "\<forall> p. prudent p \<longrightarrow> attendsPrivate p"
  shows "\<exists> p. seeksCommon p \<and> \<not> prudent p"
  using assms by blast

lemma the_argument_from_temperance_needs_an_analogy_transferring_private_scope_across_the_cardinal_virtues:
  fixes onlyPrivate cardinal :: "'h \<Rightarrow> bool"
    and temperance prudence :: "'h"
  assumes "onlyPrivate temperance"
    "cardinal temperance \<and> cardinal prudence"
    "\<forall> x y. cardinal x \<longrightarrow> cardinal y \<longrightarrow> onlyPrivate x \<longrightarrow> onlyPrivate y"
  shows "onlyPrivate prudence"
  using assms by blast

lemma the_prudent_steward_of_matthew_provides_a_scriptural_case_involving_responsibility_for_a_household:
  fixes prudent entrustedHousehold :: "'p \<Rightarrow> bool"
    and steward :: "'p"
  assumes "prudent steward \<and> entrustedHousehold steward"
  shows "\<not> (\<forall> p. prudent p \<longrightarrow> \<not> entrustedHousehold p)"
  using assms by blast

lemma legal_justice_and_political_prudence_can_share_a_common_good_while_retaining_different_formal_roles:
  fixes endOf :: "'h \<Rightarrow> 'e"
    and formalRole :: "'h \<Rightarrow> 'f"
    and politicalPrudence legalJustice :: "'h"
  assumes "endOf politicalPrudence = endOf legalJustice"
    "formalRole politicalPrudence \<noteq> formalRole legalJustice"
  shows "endOf politicalPrudence = endOf legalJustice \<and> politicalPrudence \<noteq> legalJustice"
  using assms by (rule different_formal_objects_distinguish_prudence_from_another_intellectual_habit)

lemma a_personal_good_that_requires_a_common_good_cannot_be_secured_while_its_social_condition_is_absent:
  fixes belongs :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and flourishes :: "'p \<Rightarrow> bool"
    and wellOrdered :: "'c \<Rightarrow> bool"
    and citizen :: "'p"
    and city :: "'c"
  assumes "belongs citizen city"
    "\<forall> p c. belongs p c \<longrightarrow> flourishes p \<longrightarrow> wellOrdered c"
    "\<not> wellOrdered city"
  shows "\<not> flourishes citizen"
  using assms by blast

lemma the_reach_of_common_law_supplies_a_counterexample_to_an_exclusively_private_scope_for_temperance:
  fixes temperate legallyRequired commonGood :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "temperate act \<and> legallyRequired act"
    "\<forall> a. legallyRequired a \<longrightarrow> commonGood a"
  shows "\<exists> a. temperate a \<and> commonGood a"
  using assms by blast

lemma the_first_objection_reads_the_ethics_as_a_general_identity_of_personal_and_political_prudence:
  fixes speciesOf :: "'h \<Rightarrow> 's"
    and political personal :: "'h"
  assumes "political = personal"
  shows "speciesOf political = speciesOf personal"
  using assms by metis

lemma the_identity_of_a_good_persons_and_a_good_rulers_virtue_yields_identity_of_special_habits_only_under_a_uniqueness_assumption:
  fixes belongsToGoodRuler :: "'h \<Rightarrow> bool"
    and political personal :: "'h"
  assumes "belongsToGoodRuler political \<and> belongsToGoodRuler personal"
    "\<forall> x y. belongsToGoodRuler x \<longrightarrow> belongsToGoodRuler y \<longrightarrow> x = y"
  shows "political = personal"
  using assms by blast

lemma the_ordering_of_private_to_common_good_implies_identity_of_habit_only_if_nested_ends_do_not_distinguish_habits:
  fixes endOf :: "'h \<Rightarrow> 'e"
    and speciesOf :: "'h \<Rightarrow> 's"
    and ordered :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and personal civic :: "'h"
  assumes "ordered (endOf personal) (endOf civic)"
    "\<forall> x y. ordered (endOf x) (endOf y) \<longrightarrow> speciesOf x = speciesOf y"
  shows "speciesOf personal = speciesOf civic"
  using assms by blast

datatype practical_discipline = PersonalStudy | HouseholdStudy | PoliticalStudy
datatype community_good = IndividualGood | HouseholdGood | CivicGood
fun proper_prudential_good :: "practical_discipline \<Rightarrow> community_good" where
  "proper_prudential_good PersonalStudy = IndividualGood"
| "proper_prudential_good HouseholdStudy = HouseholdGood"
| "proper_prudential_good PoliticalStudy = CivicGood"
fun discipline_for_good :: "community_good \<Rightarrow> practical_discipline" where
  "discipline_for_good IndividualGood = PersonalStudy"
| "discipline_for_good HouseholdGood = HouseholdStudy"
| "discipline_for_good CivicGood = PoliticalStudy"

lemma the_three_practical_disciplines_have_distinct_ends_for_person_household_and_city:
  "(\<forall>d. discipline_for_good (proper_prudential_good d) = d) \<and>
   (\<forall>g. proper_prudential_good (discipline_for_good g) = g)"
proof
  show "\<forall>d. discipline_for_good (proper_prudential_good d) = d"
    by (rule allI, rename_tac d, case_tac d, simp_all)
  show "\<forall>g. proper_prudential_good (discipline_for_good g) = g"
    by (rule allI, rename_tac g, case_tac g, simp_all)
qed

lemma the_political_habit_can_be_prudence_by_general_character_and_political_by_its_particular_end:
  fixes rightReasonForAction orderedToCity political :: "'h \<Rightarrow> bool"
    and habit :: "'h"
  assumes "rightReasonForAction habit"
    "orderedToCity habit"
    "\<forall> h. rightReasonForAction h \<longrightarrow> orderedToCity h \<longrightarrow> political h"
  shows "rightReasonForAction habit \<and> political habit"
  using assms by blast

lemma one_person_can_be_capable_of_ruling_and_of_obeying_without_those_abilities_becoming_one_role:
  fixes possesses :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and person :: "'p"
    and governing obeying :: "'h"
  assumes "possesses person governing \<and> possesses person obeying"
    "governing \<noteq> obeying"
  shows "\<exists> x y. x \<noteq> y \<and> possesses person x \<and> possesses person y"
  using assms by blast

lemma the_subordination_of_one_end_to_another_is_compatible_with_their_distinguishing_two_habits:
  fixes endOf :: "'h \<Rightarrow> 'e"
    and ordered :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and personal civic :: "'h"
  assumes "ordered (endOf personal) (endOf civic)"
    "endOf personal \<noteq> endOf civic"
  shows "ordered (endOf personal) (endOf civic) \<and> personal \<noteq> civic"
  using assms by metis

lemma the_objection_reads_the_politics_as_restricting_the_prudence_of_government_to_rulers_in_every_respect:
  fixes ruler governed prudent :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "governed subjectPerson"
    "\<forall> p. governed p \<longrightarrow> \<not> ruler p"
    "\<forall> p. prudent p \<longrightarrow> ruler p"
  shows "\<not> prudent subjectPerson"
  using assms by blast

lemma denying_all_deliberation_to_a_governed_person_would_exclude_prudence_given_its_relation_to_counsel:
  fixes canDeliberate prudent :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "\<not> canDeliberate subjectPerson"
    "\<forall> p. prudent p \<longrightarrow> canDeliberate p"
  shows "\<not> prudent subjectPerson"
  using assms by blast

lemma the_objection_assumes_all_prudential_command_is_command_over_other_people:
  fixes commandsOthers prudent :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "\<not> commandsOthers subjectPerson"
    "\<forall> p. prudent p \<longrightarrow> commandsOthers p"
  shows "\<not> prudent subjectPerson"
  using assms by blast

lemma particular_civic_actions_can_be_exercised_by_people_who_do_not_legislate:
  fixes governed judgesCivicParticular politicalExercise :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "governed citizen \<and> judgesCivicParticular citizen"
    "\<forall> p. judgesCivicParticular p \<longrightarrow> politicalExercise p"
  shows "\<exists> p. governed p \<and> politicalExercise p"
  using assms by blast

lemma the_absence_of_a_governing_role_from_the_description_of_a_subject_does_not_exhaust_the_subjects_personal_acts:
  fixes governed exercisesJudgment :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "governed citizen"
    "exercisesJudgment citizen"
  shows "\<not> (\<forall> p. governed p \<longrightarrow> \<not> exercisesJudgment p)"
  using assms by (rule being_governed_does_not_remove_an_agents_own_practical_judgment)

lemma rational_deliberation_can_belong_to_a_person_who_receives_direction_from_another:
  fixes receivesDirection rational canDeliberate :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "receivesDirection person"
    "rational person"
    "\<forall> p. rational p \<longrightarrow> canDeliberate p"
  shows "receivesDirection person \<and> canDeliberate person"
  using assms by blast

lemma self_command_supplies_a_case_outside_the_command_of_one_person_over_another:
  fixes directs :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "directs person person"
  shows "\<not> (\<forall> x y. directs x y \<longrightarrow> x \<noteq> y)"
  using assms by blast

end
