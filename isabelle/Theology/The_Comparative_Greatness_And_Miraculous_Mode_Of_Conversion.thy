theory The_Comparative_Greatness_And_Miraculous_Mode_Of_Conversion
  imports The_Instant_Of_Justification_And_The_Order_Of_Its_Four_Elements
begin

lemma a_comparison_confined_to_the_gift_received_places_glorification_above_wayfaring_justification:
  fixes justification glorification :: "'w"
    and resultOf :: "'w \<Rightarrow> 'g"
    and greaterGift :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and greaterWork :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "greaterGift (resultOf glorification) (resultOf justification)"
    "\<forall> x y. greaterGift (resultOf x) (resultOf y) \<longrightarrow> greaterWork x y"
  shows "greaterWork glorification justification"
  using assms by blast

lemma priority_of_a_universal_good_would_rank_creation_above_justification_if_the_comparison_crossed_every_kind_of_good:
  fixes creation conversion :: "'w"
    and commonGood personalGood :: "'w \<Rightarrow> bool"
    and greater :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "commonGood creation \<and> personalGood conversion"
    "\<forall> x y. commonGood x \<longrightarrow> personalGood y \<longrightarrow> greater x y"
  shows "greater creation conversion"
  using assms by blast

lemma the_rule_for_whole_and_part_within_a_genus_does_not_decide_a_comparison_across_grace_and_nature:
  fixes graceOfOne naturalWhole :: "'g"
    and grace natural :: "'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "grace graceOfOne \<and> natural naturalWhole"
    "\<forall> g. grace g \<longrightarrow> \<not> natural g"
    "\<forall> x y. grace x \<longrightarrow> natural y \<longrightarrow> higher x y"
  shows "higher graceOfOne naturalWhole \<and> graceOfOne \<noteq> naturalWhole"
  using assms by metis

lemma creation_and_justification_receive_different_rankings_if_the_measure_is_independence_from_existing_matter_and_its_cooperation:
  fixes creation conversion :: "'w"
    and fromNothing cooperative :: "'w \<Rightarrow> bool"
    and greaterInMode :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "fromNothing creation \<and> cooperative conversion"
    "\<forall> x y. fromNothing x \<longrightarrow> cooperative y \<longrightarrow> greaterInMode x y"
  shows "greaterInMode creation conversion"
  using assms by blast

lemma the_primacy_of_creation_in_its_manner_of_operation_does_not_entail_its_primacy_in_the_value_of_the_good_attained:
  fixes creation conversion :: "'w"
    and greaterInMode greaterInGood :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "greaterInMode creation conversion"
    "greaterInGood conversion creation"
    "\<forall> x y. greaterInGood x y \<longrightarrow> \<not> greaterInGood y x"
  shows "greaterInMode creation conversion \<and> \<not> (\<forall> x y. greaterInMode x y \<longrightarrow> greaterInGood x y)"
  using assms by blast

lemma augustines_comparison_of_a_passing_cosmos_with_an_abiding_salvation_gives_the_criterion_of_greatness_in_the_effect:
  fixes salvation world :: "'w"
    and abides passes :: "'w \<Rightarrow> bool"
    and greaterInGood :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "abides salvation \<and> passes world"
    "\<forall> x y. abides x \<longrightarrow> passes y \<longrightarrow> greaterInGood x y"
  shows "greaterInGood salvation world"
  using assms by blast

lemma the_larger_absolute_gift_and_the_greater_manifestation_of_mercy_can_fall_on_opposite_sides_of_the_same_comparison:
  fixes justification glorification :: "'g"
    and greaterAbsolutely exceedsDesert greaterMercy :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "greaterAbsolutely glorification justification"
    "exceedsDesert justification glorification"
    "\<forall> x y. exceedsDesert x y \<longrightarrow> greaterMercy x y"
    "\<forall> x y. greaterAbsolutely x y \<longrightarrow> \<not> greaterAbsolutely y x"
  shows "(greaterAbsolutely glorification justification \<and> greaterMercy justification glorification) \<and> \<not> (\<forall> x y. greaterMercy x y \<longrightarrow> greaterAbsolutely x y)"
proof -
  note relative = the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient[where exceedsDesert=exceedsDesert and greaterMercy=greaterMercy and justification=justification and glorification=glorification, OF assms(2,3)]
  from relative assms(1,4) show ?thesis by blast
qed

lemma an_ordering_of_all_wonders_by_their_good_effect_would_transfer_miraculousness_to_justification:
  fixes justification wonder :: "'w"
    and miracle :: "'w \<Rightarrow> bool"
    and greaterGood :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "miracle wonder"
    "greaterGood justification wonder"
    "\<forall> x y. greaterGood x y \<longrightarrow> miracle y \<longrightarrow> miracle x"
  shows "miracle justification"
  using assms by blast

lemma a_lesser_good_can_be_more_extraordinary_in_its_manner_of_production:
  fixes conversion bodilyWonder :: "'w"
    and greaterGood :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and unusual :: "'w \<Rightarrow> bool"
  assumes "greaterGood conversion bodilyWonder"
    "unusual bodilyWonder \<and> \<not> unusual conversion"
  shows "greaterGood conversion bodilyWonder \<and> \<not> (\<forall> x y. greaterGood x y \<longrightarrow> unusual y \<longrightarrow> unusual x)"
  using assms by blast

lemma treating_every_change_against_a_present_inclination_as_a_miracle_would_include_the_conversion_of_an_evil_will:
  fixes conversion :: "'w"
    and againstInclination miracle :: "'w \<Rightarrow> bool"
  assumes "againstInclination conversion"
    "\<forall> w. againstInclination w \<longrightarrow> miracle w"
  shows "miracle conversion"
  using assms by blast

lemma heating_water_tests_the_rule_that_any_departure_from_an_inclination_is_miraculous:
  fixes heating :: "'w"
    and againstInclination withinCausalOrder unusual :: "'w \<Rightarrow> bool"
  assumes "againstInclination heating \<and> withinCausalOrder heating"
    "\<forall> w. unusual w \<longrightarrow> \<not> withinCausalOrder w"
  shows "\<not> unusual heating \<and> \<not> (\<forall> w. againstInclination w \<longrightarrow> unusual w)"
  using assms by blast

lemma the_analogy_with_sudden_wisdom_without_study_requires_the_two_gifts_to_have_the_same_customary_means:
  fixes wisdom justice :: "'g"
    and givenWithoutStudy miraculous :: "'g \<Rightarrow> bool"
  assumes "givenWithoutStudy wisdom \<and> givenWithoutStudy justice"
    "\<forall> g h. givenWithoutStudy g \<longrightarrow> givenWithoutStudy h \<longrightarrow> miraculous g \<longrightarrow> miraculous h"
    "miraculous wisdom"
  shows "miraculous justice"
  using assms by blast

lemma bypassing_study_is_exceptional_for_learning_but_the_same_absence_of_study_need_not_bypass_the_proper_cause_of_grace:
  fixes wisdom grace :: "'g"
    and ordinaryStudy withoutStudy bypassed :: "'g \<Rightarrow> bool"
  assumes "ordinaryStudy wisdom \<and> \<not> ordinaryStudy grace"
    "withoutStudy wisdom \<and> withoutStudy grace"
    "\<forall> g. bypassed g \<longleftrightarrow> ordinaryStudy g \<and> withoutStudy g"
  shows "(bypassed wisdom \<and> \<not> bypassed grace) \<and> \<not> (\<forall> g. withoutStudy g \<longrightarrow> bypassed g)"
  using assms by blast

lemma augustines_distinction_of_the_natural_capacity_for_faith_from_its_actual_presence_preserves_both_capacity_and_gift:
  fixes believer unbeliever :: "'p"
    and capable believes received :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. capable p"
    "believes believer \<and> \<not> believes unbeliever"
    "\<forall> p. believes p \<longrightarrow> received p"
  shows "(capable believer \<and> received believer) \<and> \<not> (\<forall> p. capable p \<longrightarrow> believes p)"
  using assms by blast

lemma pauls_sudden_conversion_and_an_ordinary_conversion_share_the_divine_cause_while_differing_in_the_way_perfection_arrives:
  fixes paul ordinary :: "'p"
    and divinelyMoved capable extraordinary miraculousMode :: "'p \<Rightarrow> bool"
  assumes "divinelyMoved paul \<and> divinelyMoved ordinary"
    "capable paul \<and> capable ordinary"
    "extraordinary paul \<and> \<not> extraordinary ordinary"
    "\<forall> p. extraordinary p \<longrightarrow> miraculousMode p"
  shows "(capable paul \<and> capable ordinary) \<and> miraculousMode paul \<and> \<not> (\<forall> p. divinelyMoved p \<longrightarrow> extraordinary p)"
proof -
  note exceptional = divine_agency_alone_does_not_make_every_conversion_an_extraordinary_miracle[where divinelyMoved=divinelyMoved and extraordinary=extraordinary and miraculousMode=miraculousMode and paul=paul and ordinary=ordinary, OF assms(1,3,4)]
  from assms(2) exceptional show ?thesis by (rule conjI)
qed

end
