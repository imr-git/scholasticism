theory The_Principle_Of_Repair_And_The_Modes_Of_Acting
  imports Motives_And_The_Three_Orders_Of_Human_Action
begin

lemma the_objection_from_deuteronomy_needs_the_specific_kind_of_the_act_to_preserve_the_difference_in_the_duration_of_the_penalty:
  fixes venial mortal :: "'a"
    and endless :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "\<not> endless venial"
    "endless mortal"
    "\<forall> x y. kind x = kind y \<longrightarrow> endless x \<longrightarrow> endless y"
  shows "kind mortal \<noteq> kind venial"
  using assms by blast

lemma the_same_object_of_conversion_can_be_present_in_a_venial_first_movement_and_in_a_mortal_completed_choice:
  fixes first consented :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and kindOf :: "'o \<Rightarrow> 'k"
    and turnsFromEnd :: "'a \<Rightarrow> bool"
  assumes "objectOf first = objectOf consented"
    "\<not> turnsFromEnd first \<and> turnsFromEnd consented"
  shows "(kindOf (objectOf first) = kindOf (objectOf consented) \<and> first \<noteq> consented) \<and> \<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> turnsFromEnd y \<longrightarrow> turnsFromEnd x)"
  using assms by metis

lemma named_kinds_with_unlike_usual_gravity_yield_at_least_two_examples_of_diverse_gravity:
  fixes adultery idleSpeech :: "'a"
    and mortalByKind venialByKind :: "'a \<Rightarrow> bool"
  assumes "mortalByKind adultery \<and> venialByKind idleSpeech"
    "\<forall> a. mortalByKind a \<longrightarrow> \<not> venialByKind a"
  shows "adultery \<noteq> idleSpeech"
  using assms by metis

lemma different_gravity_can_follow_different_objects_in_typical_cases_without_gravity_partitioning_every_case_of_a_single_kind:
  fixes usual exceptional :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and mortal :: "'a \<Rightarrow> bool"
  assumes "kind usual = kind exceptional"
    "\<not> mortal usual \<and> mortal exceptional"
  shows "\<not> (\<forall> x y. kind x = kind y \<longrightarrow> mortal x = mortal y)"
  using assms by metis

lemma the_analogy_of_reward_and_punishment_gives_specific_difference_only_if_the_penalty_is_itself_the_intended_end:
  fixes x y :: "'a"
    and penalty endOf :: "'a \<Rightarrow> 'g"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "\<forall> a. endOf a = penalty a"
    "penalty x \<noteq> penalty y"
    "\<forall> u v. kind u = kind v \<longrightarrow> endOf u = endOf v"
  shows "kind x \<noteq> kind y"
  using assms by metis

lemma a_reward_intended_by_the_agent_and_a_penalty_resisted_by_the_agent_do_not_supply_the_same_intentional_relation:
  fixes goodAct fault :: "'a"
    and intendsConsequence resistsConsequence :: "'a \<Rightarrow> bool"
  assumes "intendsConsequence goodAct"
    "resistsConsequence fault"
    "\<forall> a. resistsConsequence a \<longrightarrow> \<not> intendsConsequence a"
  shows "(intendsConsequence goodAct \<and> \<not> intendsConsequence fault) \<and> goodAct \<noteq> fault"
  using assms by metis

lemma a_penalty_that_is_posterior_to_the_fault_cannot_stand_to_it_as_an_anterior_specific_difference:
  fixes penalty fault :: "'t"
    and before specifies :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before fault penalty"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
    "\<forall> x y. specifies x y \<longrightarrow> before x y"
  shows "\<not> specifies penalty fault"
  using assms by blast

lemma retaining_the_last_end_supplies_an_internal_principle_of_repair_that_aversion_from_the_end_removes:
  fixes venial mortal :: "'a"
    and retainsEnd repairFromEnd turnsAway :: "'a \<Rightarrow> bool"
  assumes "retainsEnd venial"
    "\<forall> a. retainsEnd a \<longrightarrow> repairFromEnd a"
    "turnsAway mortal"
    "\<forall> a. turnsAway a \<longrightarrow> \<not> retainsEnd a"
    "\<forall> a. repairFromEnd a \<longrightarrow> retainsEnd a"
  shows "(repairFromEnd venial \<and> \<not> repairFromEnd mortal) \<and> venial \<noteq> mortal"
proof -
  note r = preserving_the_end_leaves_a_principle_of_repair[where retainsEnd=retainsEnd and reparableByPrinciple=repairFromEnd and turnsAway=turnsAway and venial=venial and mortal=mortal, OF assms(1-4)]
  from r assms(1,5) show ?thesis by metis
qed

lemma the_gloss_on_ephesians_distinguishes_an_omitted_command_from_a_prohibited_deed_without_making_omission_equivalent_to_ignorance:
  fixes withheld performed :: "'a"
    and omission ignorant delictInGloss :: "'a \<Rightarrow> bool"
  assumes "omission withheld \<and> \<not> ignorant withheld"
    "\<not> omission performed \<and> ignorant performed"
    "\<forall> a. delictInGloss a \<longleftrightarrow> omission a"
  shows "(delictInGloss withheld \<and> \<not> delictInGloss performed) \<and> \<not> (\<forall> a. omission a \<longrightarrow> ignorant a) \<and> \<not> (\<forall> a. ignorant a \<longrightarrow> omission a)"
proof -
  have a: "omission withheld" and b: "\<not> ignorant withheld" and c: "\<not> omission performed" and d: "ignorant performed" using assms(1,2) by blast+
  note readings = the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently[where knowingOmission=withheld and unknowingCommission=performed and omission=omission and ignorant=ignorant, OF a b c d]
  from readings assms(3) a c show ?thesis by blast
qed

lemma the_two_material_sides_of_the_pauline_gloss_can_share_one_formal_order_to_the_same_end:
  fixes omission commission :: "'a"
    and endOf :: "'a \<Rightarrow> 'g"
    and classOf :: "'g \<Rightarrow> 'k"
    and performs :: "'a \<Rightarrow> bool"
  assumes "\<not> performs omission \<and> performs commission"
    "endOf omission = endOf commission"
  shows "omission \<noteq> commission \<and> classOf (endOf omission) = classOf (endOf commission)"
  using assms by metis

lemma classification_by_the_precept_violated_would_separate_the_omission_of_a_positive_precept_from_the_commission_against_a_negative_one:
  fixes omission commission :: "'a"
    and command :: "'a \<Rightarrow> 'p"
    and kind :: "'a \<Rightarrow> 'k"
    and affirmative :: "'p \<Rightarrow> bool"
  assumes "affirmative (command omission) \<and> \<not> affirmative (command commission)"
    "\<forall> x y. kind x = kind y \<longrightarrow> command x = command y"
  shows "kind omission \<noteq> kind commission"
  using assms by metis

lemma abstaining_from_injustice_and_fulfilling_what_is_due_can_be_successive_stages_in_one_virtue:
  fixes abstention fulfillment :: "'s"
    and virtue :: "'s \<Rightarrow> 'v"
    and negative positive :: "'s \<Rightarrow> bool"
  assumes "negative abstention \<and> positive fulfillment"
    "\<forall> s. negative s \<longrightarrow> \<not> positive s"
    "virtue abstention = virtue fulfillment"
  shows "(abstention \<noteq> fulfillment \<and> virtue abstention = virtue fulfillment) \<and> \<not> (\<forall> x y. virtue x = virtue y \<longrightarrow> x = y)"
  using assms by metis

lemma if_negation_has_no_direct_species_a_pure_negation_and_a_positive_act_cannot_share_a_direct_natural_species:
  fixes omission commission :: "'a"
    and naturalSpecies :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "\<forall> k. \<not> naturalSpecies omission k"
    "\<exists> k. naturalSpecies commission k"
  shows "(\<exists> k. naturalSpecies commission k) \<and> \<not> (\<exists> k. naturalSpecies commission k \<and> naturalSpecies omission k)"
  using assms by blast

lemma indirect_classification_through_a_positive_ground_is_compatible_with_lacking_a_direct_natural_species:
  fixes omission positive :: "'a"
    and kind :: "'k"
    and follows :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and direct reduced :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "follows omission positive"
    "direct positive kind"
    "\<forall> a p k. follows a p \<longrightarrow> direct p k \<longrightarrow> reduced a k"
    "\<not> direct omission kind"
  shows "(reduced omission kind \<and> \<not> direct omission kind) \<and> \<not> (\<forall> a k. reduced a k \<longrightarrow> direct a k)"
  using assms by blast

lemma taking_anothers_goods_and_withholding_what_is_due_oppose_one_another_in_performance_but_can_share_the_aim_of_avarice:
  fixes taking withholding :: "'a"
    and performs :: "'a \<Rightarrow> bool"
    and endOf :: "'a \<Rightarrow> 'g"
  assumes "performs taking"
    "\<not> performs withholding"
    "endOf taking = endOf withholding"
  shows "(taking \<noteq> withholding \<and> endOf taking = endOf withholding) \<and> \<not> (\<forall> a b. endOf a = endOf b \<longrightarrow> performs a \<longrightarrow> performs b)"
proof -
  note common = commission_and_omission_can_share_an_end[where performs=performs and endOf=endOf and taking=taking and withholding=withholding, OF assms(1-3)]
  from common assms(1,2) show ?thesis by blast
qed

lemma eating_to_excess_and_omitting_a_due_fast_can_share_a_formal_kind_through_the_same_appetite_despite_their_different_natural_forms:
  fixes excessiveFood omittedFast :: "'a"
    and naturalForm :: "'a \<Rightarrow> 'm"
    and endOf :: "'a \<Rightarrow> 'g"
    and moralForm :: "'g \<Rightarrow> 'k"
  assumes "naturalForm excessiveFood \<noteq> naturalForm omittedFast"
    "endOf excessiveFood = endOf omittedFast"
  shows "(naturalForm excessiveFood \<noteq> naturalForm omittedFast \<and> moralForm (endOf excessiveFood) = moralForm (endOf omittedFast)) \<and> \<not> (\<forall> x y. moralForm (endOf x) = moralForm (endOf y) \<longrightarrow> naturalForm x = naturalForm y)"
  using assms by metis

end
