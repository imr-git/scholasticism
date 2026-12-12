theory Reason_Foresight_And_Circumstance_Disputed
  imports Memory_Understanding_And_Learning_Disputed
begin

lemma calling_reason_the_subject_of_prudence_would_exclude_it_as_a_part_if_the_term_designated_only_the_faculty:
  fixes subjectOf partOf :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and reason prudence :: "'h"
  assumes "subjectOf reason prudence"
    "\<forall> x y. subjectOf x y \<longrightarrow> \<not> partOf x y"
  shows "\<not> partOf reason prudence"
  using assms by blast

lemma the_argument_from_demonstrative_certainty_assumes_special_need_for_reason_tracks_greater_certainty:
  fixes moreCertain greaterNeed :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and demonstration prudence :: "'h"
  assumes "moreCertain demonstration prudence"
    "\<forall> x y. moreCertain x y \<longrightarrow> greaterNeed x y"
    "\<forall> x y. greaterNeed x y \<longrightarrow> \<not> greaterNeed y x"
  shows "\<not> greaterNeed prudence demonstration"
  using assms by blast

lemma the_redundancy_objection_requires_identity_of_faculty_to_entail_identity_of_act:
  fixes faculty :: "'a \<Rightarrow> 'f"
    and understanding reasoning :: "'a"
  assumes "faculty understanding = faculty reasoning"
    "\<forall> x y. faculty x = faculty y \<longrightarrow> x = y"
  shows "understanding = reasoning"
  using assms by blast

lemma macrobiuss_plotinian_list_ascribes_reason_to_the_integral_conditions_of_prudence:
  fixes namedInDivision requiredAct :: "'h \<Rightarrow> bool"
    and reasoning :: "'h"
  assumes "namedInDivision reasoning"
    "\<forall> h. namedInDivision h \<longrightarrow> requiredAct h"
  shows "requiredAct reasoning"
  using assms by blast

lemma the_good_use_of_a_faculty_can_be_required_of_someone_who_already_possesses_the_faculty:
  fixes hasReason usesReasonWell :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasReason person"
    "\<not> usesReasonWell person"
  shows "\<not> (\<forall> p. hasReason p \<longrightarrow> usesReasonWell p)"
  using assms by blast

lemma two_different_fitting_responses_explain_why_a_single_determinate_artistic_rule_cannot_settle_every_practical_case:
  fixes fittingResponse :: "'c \<Rightarrow> 'a"
    and first second :: "'c"
  assumes "fittingResponse first \<noteq> fittingResponse second"
  shows "\<not> (\<exists> fixedResponse. \<forall> c. fittingResponse c = fixedResponse)"
  using assms by (rule one_invariant_response_cannot_realize_two_different_circumstantial_means)

lemma one_intellectual_faculty_can_account_for_distinct_acts_of_insight_and_discursive_inquiry:
  fixes rationalPower understandingPower :: "'e"
    and initialPrinciple conclusion :: "'f"
    and powerAt :: "'f \<Rightarrow> 'e"
    and grasp inquiry :: "'a"
  assumes "powerAt initialPrinciple = understandingPower"
    "powerAt conclusion = rationalPower"
    "powerAt initialPrinciple = powerAt conclusion"
    "grasp \<noteq> inquiry"
  shows "rationalPower = understandingPower \<and> grasp \<noteq> inquiry"
proof
  show "rationalPower = understandingPower"
    by (rule reasoning_starts_and_ends_in_the_power_of_understanding[where reason=rationalPower and understanding=understandingPower and initialPrinciple=initialPrinciple and conclusion=conclusion and powerAt=powerAt, OF assms(1,2,3)])
  show "grasp \<noteq> inquiry" by (rule assms(4))
qed

lemma a_whole_cannot_be_its_own_proper_part_so_identifying_foresight_and_prudence_would_defeat_the_classification:
  fixes properPart :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and foresight prudence :: "'h"
  assumes "foresight = prudence"
    "\<forall> x. \<not> properPart x x"
  shows "\<not> properPart foresight prudence"
  using assms by metis

lemma a_speculative_use_of_vision_would_exclude_foresight_only_if_every_use_of_that_term_had_the_same_formal_object:
  fixes speculative practical belongsToPrudence :: "'h \<Rightarrow> bool"
    and foresight :: "'h"
  assumes "speculative foresight"
    "\<forall> h. speculative h \<longrightarrow> \<not> practical h"
    "\<forall> h. belongsToPrudence h \<longrightarrow> practical h"
  shows "\<not> belongsToPrudence foresight"
  using assms by blast

lemma the_objection_from_the_three_acts_assumes_a_component_must_explicitly_name_one_of_them:
  fixes namesOneOfThree partOfPrudence :: "'h \<Rightarrow> bool"
    and foresight :: "'h"
  assumes "\<not> namesOneOfThree foresight"
    "\<forall> h. partOfPrudence h \<longrightarrow> namesOneOfThree h"
  shows "\<not> partOfPrudence foresight"
  using assms by blast

lemma cicero_and_macrobius_independently_include_foresight_in_their_classifications:
  fixes ciceroList macrobiusList :: "'h \<Rightarrow> bool"
    and foresight :: "'h"
  assumes "ciceroList foresight"
    "macrobiusList foresight"
  shows "\<exists> h. ciceroList h \<and> macrobiusList h"
  using assms by blast

lemma a_principal_requirement_can_lend_its_name_to_a_whole_with_other_requirements:
  fixes condition :: "'h \<Rightarrow> bool"
    and orderedTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and memory foresight :: "'h"
  assumes "condition memory \<and> condition foresight"
    "memory \<noteq> foresight"
    "orderedTo memory foresight"
  shows "condition foresight \<and> (\<exists> h. condition h \<and> h \<noteq> foresight \<and> orderedTo h foresight)"
  using assms by blast

lemma distance_from_a_learners_present_knowledge_and_distance_in_time_are_different_relations:
  fixes unknownToLearner remoteInTime :: "'o \<Rightarrow> bool"
    and necessaryTruth :: "'o"
  assumes "unknownToLearner necessaryTruth"
    "\<not> remoteInTime necessaryTruth"
  shows "\<not> (\<forall> x. unknownToLearner x \<longrightarrow> remoteInTime x)"
  using assms by blast

lemma ordering_a_means_to_an_end_can_require_all_three_acts_without_the_word_foresight_naming_each_one:
  fixes ordered counsel judgmentSound command :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. ordered a \<longrightarrow> counsel a \<and> judgmentSound a \<and> command a"
    "\<not> counsel act \<or> \<not> judgmentSound act \<or> \<not> command act"
  shows "\<not> ordered act"
  using assms by blast

lemma the_objection_to_circumspection_confuses_unbounded_possible_conditions_with_all_the_conditions_of_one_act:
  fixes known :: "'c \<Rightarrow> bool"
    and circumspect :: "bool"
  assumes "\<not> (\<forall> c. known c)"
    "circumspect \<longrightarrow> (\<forall> c. known c)"
  shows "\<not> circumspect"
  using assms by blast

lemma assigning_circumstances_to_moral_virtue_excludes_prudence_only_if_the_same_feature_cannot_serve_two_offices:
  fixes relevantToMorals relevantToPrudence :: "'c \<Rightarrow> bool"
    and circumstance :: "'c"
  assumes "relevantToMorals circumstance"
    "\<forall> c. relevantToMorals c \<longrightarrow> \<not> relevantToPrudence c"
  shows "\<not> relevantToPrudence circumstance"
  using assms by blast

lemma the_inference_from_seeing_the_distant_to_seeing_all_circumstances_requires_a_single_scale_of_difficulty:
  fixes graspsEnd :: "'p \<Rightarrow> bool"
    and sees :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and agent :: "'p"
    and circumstance :: "'c"
  assumes "graspsEnd agent"
    "\<forall> p. graspsEnd p \<longrightarrow> (\<forall> c. sees p c)"
  shows "sees agent circumstance"
  using assms by blast

lemma macrobius_assigns_circumspection_a_place_in_his_division_of_prudence:
  fixes listedByMacrobius integral :: "'h \<Rightarrow> bool"
    and circumspection :: "'h"
  assumes "listedByMacrobius circumspection"
    "\<forall> h. listedByMacrobius h \<longrightarrow> integral h"
  shows "integral circumspection"
  using assms by blast

lemma a_judgment_depending_on_two_present_circumstances_is_stable_under_changes_to_other_possible_circumstances:
  fixes first second :: 'c and assess :: "bool \<Rightarrow> bool \<Rightarrow> 'a"
    and earlier later :: "'c \<Rightarrow> bool"
  assumes "earlier first = later first" "earlier second = later second"
  shows "assess (earlier first) (earlier second) = assess (later first) (later second)"
  using assms by simp

lemma a_circumstance_can_be_determined_by_prudence_and_improve_the_structure_of_the_moral_act:
  fixes determined :: "'c \<Rightarrow> bool"
    and perfects :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and circumstance :: "'c"
    and action :: "'a"
  assumes "determined circumstance"
    "perfects circumstance action"
  shows "\<exists> c. determined c \<and> perfects c action"
  using assms by blast

lemma the_fittingness_of_praise_in_general_leaves_a_separate_judgment_about_its_fittingness_in_these_circumstances:
  fixes ordinarilyApt :: "'a \<Rightarrow> bool"
    and aptHere :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and praise :: "'a"
    and circumstance :: "'c"
  assumes "ordinarilyApt praise"
    "\<not> aptHere praise circumstance"
  shows "\<not> (\<forall> a. ordinarilyApt a \<longrightarrow> (\<forall> c. aptHere a c))"
  using assms by (rule praise_can_fail_its_purpose_in_a_particular_circumstance)

lemma the_objection_against_caution_treats_bad_use_of_virtue_as_the_only_possible_object_of_caution:
  fixes canBeMisused needsCaution :: "'h \<Rightarrow> bool"
    and virtue :: "'h"
  assumes "\<not> canBeMisused virtue"
    "\<forall> h. needsCaution h \<longrightarrow> canBeMisused h"
  shows "\<not> needsCaution virtue"
  using assms by blast

lemma the_health_analogy_requires_identity_of_office_in_addition_to_a_shared_art:
  fixes belongsTo :: "'a \<Rightarrow> 'h"
    and securingGood avoidingEvil :: "'a"
  assumes "belongsTo securingGood = belongsTo avoidingEvil"
    "\<forall> x y. belongsTo x = belongsTo y \<longrightarrow> x = y"
  shows "securingGood = avoidingEvil"
  using assms by blast

lemma the_impossibility_of_preventing_every_evil_excludes_caution_only_if_caution_requires_universal_prevention:
  fixes preventable :: "'h \<Rightarrow> bool"
    and exercisesCaution :: "bool"
  assumes "\<not> (\<forall> h. preventable h)"
    "exercisesCaution \<longrightarrow> (\<forall> h. preventable h)"
  shows "\<not> exercisesCaution"
  using assms by blast

lemma the_exhortation_in_ephesians_authorizes_care_in_the_conduct_of_life:
  fixes commended concernsConduct :: "'a \<Rightarrow> bool"
    and walkingCarefully :: "'a"
  assumes "commended walkingCarefully"
    "concernsConduct walkingCarefully"
  shows "\<exists> a. commended a \<and> concernsConduct a"
  using assms by blast

lemma caution_can_concern_an_impediment_to_a_virtuous_act_while_leaving_the_act_as_such_desirable:
  fixes shouldAvoid :: "'a \<Rightarrow> bool"
    and impedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and obstacle virtuousAct :: "'a"
  assumes "shouldAvoid obstacle"
    "\<not> shouldAvoid virtuousAct"
    "impedes obstacle virtuousAct"
  shows "impedes obstacle virtuousAct \<and> obstacle \<noteq> virtuousAct"
  using assms by metis

lemma removing_an_extrinsic_impediment_can_differ_from_pursuing_a_good_under_its_ordinary_description:
  fixes orderedToGood removesExtrinsicObstacle :: "'a \<Rightarrow> bool"
    and pursuit precaution :: "'a"
  assumes "orderedToGood pursuit \<and> orderedToGood precaution"
    "removesExtrinsicObstacle precaution \<and> \<not> removesExtrinsicObstacle pursuit"
  shows "orderedToGood pursuit \<and> orderedToGood precaution \<and> pursuit \<noteq> precaution"
  using assms by metis

lemma the_possibility_of_reducing_harm_is_distinct_from_the_possibility_of_preventing_every_contingency:
  fixes canPrevent canMitigate :: "'e \<Rightarrow> bool"
    and usual unexpected :: "'e"
  assumes "canPrevent usual"
    "\<not> canPrevent unexpected \<and> canMitigate unexpected"
  shows "(\<exists> e. canPrevent e) \<and> (\<exists> e. canMitigate e \<and> \<not> canPrevent e) \<and> \<not> (\<forall> e. canPrevent e)"
  using assms by blast

end
