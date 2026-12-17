theory Aquinas_BeingIntelligibilityAndTheOrderOfDesire
  imports Being_And_Goodness Aquinas_TheBuriedStoneAndTheTruthOfJudgment
begin

lemma separate_primary_subjects_exclude_convertibility_if_the_primary_subject_exhausts_each_predicate:
  fixes externalObject :: "'kind"
    and being trueItem inThought :: "'kind \<Rightarrow> bool"
  assumes "being externalObject \<and> \<not> inThought externalObject"
    "\<forall> x. trueItem x \<longrightarrow> inThought x"
  shows "\<not> (\<forall> x. being x \<longleftrightarrow> trueItem x)"
  using assms by auto

lemma a_correct_negative_claim_has_a_nonexistent_subject_under_its_intended_description:
  fixes missing :: "'kind"
    and realized correctlyDenied mentionedInTruth :: "'kind \<Rightarrow> bool"
  assumes "\<not> realized missing"
    "\<forall> d. \<not> realized d \<longrightarrow> correctlyDenied d"
    "\<forall> d. correctlyDenied d \<longrightarrow> mentionedInTruth d"
  shows "mentionedInTruth missing \<and> \<not> (\<forall> d. mentionedInTruth d \<longrightarrow> realized d)"
  using assms by auto

lemma an_alleged_priority_of_the_true_blocks_convertibility_only_with_an_extra_priority_rule:
  fixes truth being :: "'kind"
    and presupposes prior convertible :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presupposes being truth"
    "\<forall> x y. presupposes x y \<longrightarrow> prior y x"
    "\<forall> x y. prior x y \<longrightarrow> \<not> convertible x y"
  shows "\<not> convertible truth being"
  using assms by auto

lemma aristotles_comparison_preserves_the_order_of_being_in_the_order_of_truth:
  fixes cause effect :: "'kind"
    and priorBeing priorTruth :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "priorBeing cause effect"
    "\<forall> x y. priorBeing x y \<longleftrightarrow> priorTruth x y"
  shows "priorTruth cause effect \<and> \<not> (priorBeing cause effect \<and> \<not> priorTruth cause effect)"
  using assms by auto

lemma being_goodness_and_truth_can_apply_to_the_same_subject_through_different_relations:
  fixes being knowable trueItem good perfect actual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. being x \<longleftrightarrow> knowable x"
    "\<forall> x. trueItem x \<longleftrightarrow> knowable x"
    "\<forall> x. being x \<longrightarrow> good x"
    "\<forall> x. good x \<longrightarrow> perfect x"
    "\<forall> x. perfect x \<longrightarrow> actual x"
    "\<forall> x. actual x \<longrightarrow> being x"
  shows "\<forall> x. (being x \<longleftrightarrow> trueItem x) \<and> (being x \<longleftrightarrow> good x)"
  using truth_and_being_are_convertible[where being=being and knowable=knowable and trueOfThing=trueItem, OF assms(1,2)] augustines_qualified_testimony_supplies_one_direction_of_convertibility[where being=being and good=good and perfect=perfect and actual=actual, OF assms(3)[rule_format] assms(4)[rule_format] assms(5)[rule_format] assms(6)[rule_format]] by blast

lemma the_soul_can_receive_a_stones_form_without_containing_the_material_stone:
  fixes soul stone :: "'person"
    and formOf :: "'person \<Rightarrow> 'kind"
    and knows containsObject :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and receivesForm :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows soul stone \<and> \<not> containsObject soul stone"
    "\<forall> p x. knows p x \<longrightarrow> receivesForm p (formOf x)"
  shows "receivesForm soul (formOf stone) \<and> \<not> (\<forall> p x. knows p x \<longrightarrow> containsObject p x)"
  using assms by auto

lemma manifesting_a_thing_and_being_the_thing_manifested_do_not_require_identity_of_bearers:
  fixes stone :: "'person"
    and judgmentCase :: "'kind"
    and being trueAsThing :: "'person \<Rightarrow> bool"
    and manifests :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and correct :: "'kind \<Rightarrow> bool"
  assumes "being stone"
    "\<forall> x. being x \<longleftrightarrow> trueAsThing x"
    "manifests judgmentCase stone"
    "\<forall> j x. manifests j x \<longrightarrow> trueAsThing x \<longrightarrow> correct j"
  shows "trueAsThing stone \<and> manifests judgmentCase stone \<and> correct judgmentCase"
  using assms by auto

lemma no_natural_number_precedes_zero_by_one_yet_that_denial_is_a_determinate_truth:
  fixes n :: "nat"
  shows "n + 1 \<noteq> 0"
  by simp

lemma knowing_a_being_need_not_include_considering_its_intelligibility_as_an_object:
  fixes objectKnown :: "'kind"
    and graspsBeing intelligible considersTruth :: "'kind \<Rightarrow> bool"
  assumes "graspsBeing objectKnown \<and> \<not> considersTruth objectKnown"
    "\<forall> x. graspsBeing x \<longrightarrow> intelligible x"
    "\<forall> x. considersTruth x \<longrightarrow> graspsBeing x"
  shows "intelligible objectKnown \<and> (\<forall> x. considersTruth x \<longrightarrow> graspsBeing x) \<and> \<not> (\<forall> x. graspsBeing x \<longrightarrow> considersTruth x)"
  using assms by auto

lemma truth_as_the_good_of_the_intellect_is_particular_within_the_order_of_desirability:
  fixes intellectualGood generalGood :: "'kind"
    and fallsUnder priorInDesire :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fallsUnder intellectualGood generalGood"
    "\<forall> x y. fallsUnder x y \<longrightarrow> priorInDesire y x"
  shows "priorInDesire generalGood intellectualGood"
  using assms by auto

lemma priority_of_existence_would_control_priority_of_account_only_if_the_two_orders_agreed:
  fixes externalGood judgmentOfTruth :: "'kind"
    and priorInBeing priorInAccount :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "priorInBeing externalGood judgmentOfTruth"
    "\<forall> x y. priorInBeing x y \<longrightarrow> priorInAccount x y"
  shows "priorInAccount externalGood judgmentOfTruth"
  using assms by auto

lemma the_goodness_of_a_moral_virtue_establishes_the_goodness_of_truthfulness:
  fixes truthfulness :: "'kind"
    and virtuousQuality goodQuality :: "'kind \<Rightarrow> bool"
  assumes "virtuousQuality truthfulness"
    "\<forall> q. virtuousQuality q \<longrightarrow> goodQuality q"
  shows "goodQuality truthfulness"
  using assms by auto

lemma a_mathematical_equality_can_be_proved_without_a_premise_about_what_anyone_seeks:
  fixes x y :: "nat"
    and desired :: "nat \<Rightarrow> bool"
  shows "x + y = y + x \<and> (desired (x + y) \<longleftrightarrow> desired (y + x))"
  by (simp add: add.commute)

lemma the_account_of_good_adds_perfection_to_the_being_already_considered_as_true:
  fixes being truth good perfection :: "'kind"
    and directlyRegards requires :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "directlyRegards truth being"
    "requires good perfection"
    "requires perfection being"
    "\<not> requires truth perfection"
  shows "directlyRegards truth being \<and> (\<exists> c. requires good c \<and> requires c being \<and> \<not> requires truth c)"
  using assms by auto

lemma the_priority_of_cognition_to_appetite_orders_their_respective_objects:
  fixes truth good cognition appetite :: "'kind"
    and correlates prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "correlates truth cognition"
    "correlates good appetite"
    "prior cognition appetite"
    "\<forall> a c x y. correlates a x \<longrightarrow> correlates c y \<longrightarrow> prior x y \<longrightarrow> prior a c"
  shows "prior truth good"
  using priority_of_truth_relative_to_appetite[where truth=truth and good=good and knowledge=cognition and appetite=appetite and correlates=correlates and prior=prior, OF assms] .

lemma the_relative_orders_of_desirable_and_intelligible_objects_can_be_reversed:
  fixes truth good :: "'kind"
    and priorAsDesirable priorAsIntelligible :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "priorAsDesirable good truth"
    "priorAsIntelligible truth good"
    "\<forall> x y. priorAsIntelligible x y \<longrightarrow> \<not> priorAsIntelligible y x"
  shows "priorAsDesirable good truth \<and> \<not> (\<forall> x y. priorAsDesirable x y \<longrightarrow> priorAsIntelligible x y)"
  using assms by auto

lemma direct_apprehension_reflection_on_knowledge_and_reflection_on_desire_have_ordered_positions:
  fixes beingStage truthStage goodStage :: "nat"
  assumes "beingStage < truthStage"
    "truthStage < goodStage"
  shows "beingStage < goodStage \<and> \<not> goodStage < truthStage"
  using assms by auto

lemma distinguishing_truthfulness_truth_of_life_and_justice_prevents_a_moral_definition_from_swallowing_every_truth:
  fixes speech life payment equality :: "'kind"
    and showsSelf fulfillsCalling paysDue trueInOwnOrder :: "'kind \<Rightarrow> bool"
  assumes "showsSelf speech \<and> fulfillsCalling life \<and> paysDue payment"
    "trueInOwnOrder equality \<and> \<not> showsSelf equality"
    "\<forall> x. showsSelf x \<longrightarrow> trueInOwnOrder x"
    "\<forall> x. fulfillsCalling x \<longrightarrow> trueInOwnOrder x"
    "\<forall> x. paysDue x \<longrightarrow> trueInOwnOrder x"
  shows "trueInOwnOrder speech \<and> trueInOwnOrder life \<and> trueInOwnOrder payment \<and> \<not> (\<forall> x. trueInOwnOrder x \<longrightarrow> showsSelf x)"
  using assms by auto

end
