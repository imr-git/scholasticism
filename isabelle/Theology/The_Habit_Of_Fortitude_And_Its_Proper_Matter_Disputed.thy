theory The_Habit_Of_Fortitude_And_Its_Proper_Matter_Disputed
  imports Parentage_And_The_General_Claims_Of_Neighbors_In_The_Decalogue_Disputed
begin

lemma pauls_saying_appears_to_exclude_fortitude_only_if_strength_and_weakness_are_attributed_in_one_respect:
  fixes perfectedVirtue requiresWeakness :: "'h \<Rightarrow> bool"
    and fortitude :: "'h"
  assumes "\<forall> h. perfectedVirtue h \<longrightarrow> requiresWeakness h"
    "\<not> requiresWeakness fortitude"
  shows "\<not> perfectedVirtue fortitude"
  using assms by blast

lemma the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue:
  fixes appearsCourageous choosesDueEnd fromVirtue :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "appearsCourageous act"
    "\<not> choosesDueEnd act"
    "\<forall> a. fromVirtue a \<longrightarrow> choosesDueEnd a"
  shows "\<exists> a. appearsCourageous a \<and> \<not> fromVirtue a"
  using assms by blast

lemma an_exclusively_bodily_location_would_exclude_the_virtue_of_the_mind:
  fixes qualityOfMind virtueOfPerson :: "'h \<Rightarrow> bool"
    and strength :: "'h"
  assumes "\<forall> h. virtueOfPerson h \<longrightarrow> qualityOfMind h"
    "\<not> qualityOfMind strength"
  shows "\<not> virtueOfPerson strength"
  using assms by blast

lemma augustines_enumeration_and_the_preservation_of_a_rational_good_supply_distinct_grounds_for_classifying_fortitude:
  fixes resists preserves beneficial :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "resists deed"
    "\<forall> a. resists a \<longrightarrow> preserves a"
    "\<forall> a. preserves a \<longrightarrow> beneficial a"
  shows "beneficial deed"
  by (rule firmness_can_preserve_the_good_of_reason_against_an_obstacle[where resistsDisplacingFear=resists and preservesReasonedGood=preserves]) (use assms in auto)+

lemma paul_can_describe_bodily_weakness_in_someone_who_endures_it_with_strength_of_mind:
  fixes weakInBody strongInMind :: "'p \<Rightarrow> bool"
    and sufferer :: "'p"
  assumes "weakInBody sufferer"
    "strongInMind sufferer"
  shows "\<not> (\<forall> p. weakInBody p \<longrightarrow> \<not> strongInMind p)"
  using assms by blast

datatype ground_of_apparent_courage = UnawareOfDifficulty | ConfidenceFromExperience | LearnedSkill | PassionAlone | ChoiceOfAnotherEnd
datatype explanation_of_appearance = DiminishedDifficulty | ImmediateImpulse | DifferentEnd
fun explanation_of where
  "explanation_of UnawareOfDifficulty = DiminishedDifficulty" |
  "explanation_of ConfidenceFromExperience = DiminishedDifficulty" |
  "explanation_of LearnedSkill = DiminishedDifficulty" |
  "explanation_of PassionAlone = ImmediateImpulse" |
  "explanation_of ChoiceOfAnotherEnd = DifferentEnd"
lemma five_grounds_of_apparent_courage_fall_under_three_distinct_kinds_of_explanation:
  "(explanation_of g = DiminishedDifficulty \<longleftrightarrow> g = UnawareOfDifficulty \<or> g = ConfidenceFromExperience \<or> g = LearnedSkill) \<and>
   (explanation_of g = ImmediateImpulse \<longleftrightarrow> g = PassionAlone) \<and>
   (explanation_of g = DifferentEnd \<longleftrightarrow> g = ChoiceOfAnotherEnd)"
  by (cases g) simp_all

lemma a_bodily_temperament_can_supply_an_inclination_without_constituting_the_completed_virtue_of_courage:
  fixes naturalBeginning fixedMode complete :: "'h \<Rightarrow> bool"
    and temperament :: "'h"
  assumes "naturalBeginning temperament"
    "\<forall> h. naturalBeginning h \<longrightarrow> fixedMode h"
    "\<forall> h. complete h \<longrightarrow> \<not> fixedMode h"
  shows "naturalBeginning temperament \<and> \<not> complete temperament"
  by (rule natural_aptitude_leaves_variable_action_to_formation[where fixedMode=fixedMode]) (use assms in auto)+

lemma the_common_name_for_virtue_in_wisdom_does_not_by_itself_identify_all_its_particular_uses:
  fixes commonName particularUse :: "'w \<Rightarrow> bool"
    and wordUsed :: "'w"
  assumes "commonName wordUsed"
    "\<forall> w. commonName w \<longrightarrow> \<not> particularUse w"
  shows "\<not> particularUse wordUsed"
  using assms by blast

lemma ambroses_description_of_defending_all_virtues_excludes_a_special_virtue_only_under_an_exclusivity_premise:
  fixes protectsAll special :: "'v \<Rightarrow> bool"
    and fortitude :: "'v"
  assumes "protectsAll fortitude"
    "\<forall> v. special v \<longrightarrow> \<not> protectsAll v"
  shows "\<not> special fortitude"
  using assms by blast

lemma the_stability_required_for_all_virtuous_action_gives_the_term_fortitude_a_general_use:
  fixes fromVirtue firm bearsBroadDescription :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fromVirtue a \<longrightarrow> firm a"
    "\<forall> a. firm a \<longrightarrow> bearsBroadDescription a"
  shows "\<forall> a. fromVirtue a \<longrightarrow> bearsBroadDescription a"
  using assms by blast

lemma gregory_can_enumerate_fortitude_separately_even_though_firmness_belongs_to_temperance_as_well:
  fixes firm :: "'h \<Rightarrow> bool"
    and matter :: "'h \<Rightarrow> 'o"
    and courage temperance :: "'h"
  assumes "firm courage"
    "firm temperance"
    "matter courage \<noteq> matter temperance"
  shows "firm courage \<and> firm temperance \<and> courage \<noteq> temperance"
  by (rule special_matter_distinguishes_cardinal_habits[where matter=matter]) (use assms in auto)+

lemma the_use_of_virtue_for_resisting_corruption_is_narrower_than_its_use_for_acting_well:
  fixes wellDone resistsCorruption :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "wellDone ordinary"
    "\<not> resistsCorruption ordinary"
  shows "\<not> (\<forall> a. wellDone a \<longrightarrow> resistsCorruption a)"
  using assms by blast

lemma ability_to_hold_firm_at_the_greater_difficulty_can_assist_under_a_lesser_one:
  fixes noHarderThan :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and canStandFirm :: "'d \<Rightarrow> bool"
    and lesser greater :: "'d"
  assumes "noHarderThan lesser greater"
    "canStandFirm greater"
    "\<forall> a b. noHarderThan a b \<longrightarrow> canStandFirm b \<longrightarrow> canStandFirm a"
  shows "canStandFirm lesser \<and> canStandFirm greater"
  using assms by blast

lemma the_argument_from_firmness_establishes_a_general_condition_without_exhausting_the_strict_meaning:
  fixes firm graveDanger strictlyCourageous :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "firm ordinary"
    "\<not> graveDanger ordinary"
    "\<forall> a. strictlyCourageous a \<longrightarrow> graveDanger a"
  shows "\<exists> a. firm a \<and> \<not> strictlyCourageous a"
  by (rule general_firmness_extends_beyond_fortitude_in_its_specific_matter[where honestReturn=ordinary and graveDanger=graveDanger]) (use assms in auto)+

lemma gregorys_description_of_resisting_pleasure_excludes_fear_only_if_the_two_kinds_of_matter_are_mutually_exclusive:
  fixes concernsPleasure concernsFear :: "'v \<Rightarrow> bool"
    and courage :: "'v"
  assumes "concernsPleasure courage"
    "\<forall> v. concernsPleasure v \<longrightarrow> \<not> concernsFear v"
  shows "\<not> concernsFear courage"
  using assms by blast

lemma describing_a_danger_as_external_does_not_establish_that_fear_has_no_role_in_facing_it:
  fixes meetsExternalDanger orderedThroughFear :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "meetsExternalDanger act"
    "\<forall> a. meetsExternalDanger a \<longrightarrow> \<not> orderedThroughFear a"
  shows "\<not> orderedThroughFear act"
  using assms by blast

lemma opposition_of_hope_and_fear_can_be_established_by_their_different_formal_objects:
  fixes object :: "'a \<Rightarrow> 'g"
    and apprehendedGood apprehendedEvil :: "'g \<Rightarrow> bool"
    and fear hope :: "'a"
  assumes "apprehendedEvil (object fear)"
    "apprehendedGood (object hope)"
    "\<forall> g. apprehendedGood g \<longrightarrow> \<not> apprehendedEvil g"
  shows "object fear \<noteq> object hope"
  by (rule fear_and_hope_distinguished_by_object[where apprehendedGood=apprehendedGood and apprehendedEvil=apprehendedEvil]) (use assms in auto)+

lemma aristotles_two_passions_of_fortitude_require_restraint_of_fear_and_moderation_of_daring:
  fixes courageous checksFear moderatesDaring :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "courageous act"
    "\<forall> a. courageous a \<longrightarrow> checksFear a"
    "\<forall> a. courageous a \<longrightarrow> moderatesDaring a"
  shows "checksFear act \<and> moderatesDaring act"
  by (rule fortitude_moderates_both_recoil_and_excessive_daring[where courageous=courageous]) (use assms in auto)+

lemma the_broader_description_in_gregory_can_include_exercises_of_temperance_as_well_as_strict_fortitude:
  fixes generallyFirm strictFortitude :: "'a \<Rightarrow> bool"
    and temperate courageous :: "'a"
  assumes "generallyFirm temperate \<and> generallyFirm courageous"
    "\<not> strictFortitude temperate \<and> strictFortitude courageous"
  shows "generallyFirm temperate \<and> generallyFirm courageous \<and> temperate \<noteq> courageous"
  using assms by metis

lemma a_danger_can_draw_the_will_away_from_reason_through_the_fear_it_arouses:
  fixes drawsBack fears :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
    and person :: "'p"
    and danger :: "'d"
  assumes "\<forall> p d. drawsBack p d \<longrightarrow> fears p d"
    "\<not> fears person danger"
  shows "\<not> drawsBack person danger"
  using assms by blast

lemma fear_and_daring_share_an_arduous_evil_whereas_hope_looks_to_an_arduous_good:
  "passion_object Fear = passion_object Daring \<and> passion_object Fear \<noteq> passion_object Hope"
proof
  from fear_and_daring_pair show "passion_object Fear = passion_object Daring" by (rule conjunct2)
  show "passion_object Fear \<noteq> passion_object Hope" by simp
qed

end
