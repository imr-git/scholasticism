theory Honey_Honour_And_The_Pleasure_Of_Understanding
  imports Moral_Delight
begin

lemma the_same_object_can_be_seen_and_understood_with_different_delight_in_the_acts:
  assumes same: "obj sees = obj understands"
    and perfection: "morePerfect understands sees" and reflection: "betterKnown understands sees"
    and measure: "\<forall>x y. morePerfect x y \<longrightarrow> betterKnown x y \<longrightarrow> moreEnjoyed x y"
    and strict: "\<And>x. \<not> moreEnjoyed x x"
  shows "(\<exists>a. morePerfect a sees \<and> moreEnjoyed a sees) \<and> (obj sees = obj understands \<and> sees \<noteq> understands)"
proof -
  have witness: "\<exists>a. morePerfect a sees \<and> moreEnjoyed a sees"
    by (rule intellectual_delight_in_its_own_operation[OF perfection reflection measure])
  have distinct: "sees \<noteq> understands" using perfection reflection measure strict by auto
  from witness same distinct show ?thesis by blast
qed

lemma retaining_understanding_outranks_retaining_wealth_through_the_intermediate_choice_of_sight:
  assumes "prefers sight wealth" "prefers mind sight"
    "\<And>x y z. prefers x y \<Longrightarrow> prefers y z \<Longrightarrow> prefers x z" "\<And>x. \<not> prefers x x"
  shows "prefers mind wealth \<and> mind \<noteq> sight \<and> sight \<noteq> wealth"
  using assms by auto

lemma the_three_reasons_for_a_better_union_supply_the_third_part_of_the_unqualified_comparison:
  assumes "good spiritual bodily" "recipient spiritual bodily"
    "depth spiritual bodily" "completion spiritual bodily" "stability spiritual bodily"
    "\<And>a b. depth a b \<Longrightarrow> completion a b \<Longrightarrow> stability a b \<Longrightarrow> betterUnion a b"
    "\<And>a b. good a b \<Longrightarrow> recipient a b \<Longrightarrow> betterUnion a b \<Longrightarrow> delight a b"
  shows "betterUnion spiritual bodily \<and> delight spiritual bodily"
  using assms by blast

lemma two_of_three_choosing_relief_does_not_set_the_order_of_unrestricted_preference:
  shows "\<exists>(canContemplate::bool option \<Rightarrow> bool) choosesRelief (worth::bool \<Rightarrow> nat).
    (\<forall>p. choosesRelief p \<longleftrightarrow> \<not> canContemplate p) \<and>
    choosesRelief None \<and> choosesRelief (Some False) \<and> \<not> choosesRelief (Some True) \<and> worth False < worth True"
  by (rule exI[of _ "\<lambda>p. p = Some True"], rule exI[of _ "\<lambda>p. p \<noteq> Some True"],
    rule exI[of _ "\<lambda>k. if k then 2 else 1"]) simp

lemma a_greater_bodily_effect_is_compatible_with_less_intrinsic_worth_and_with_spiritual_overflow:
  shows "\<exists>(effect::bool \<Rightarrow> nat) worth. 0 < effect True \<and> effect True < effect False \<and> (worth False::nat) < worth True"
  by (rule exI[of _ "\<lambda>k. if k then 1 else 2"], rule exI[of _ "\<lambda>k. if k then 2 else 1"]) simp

lemma needing_the_bridle_of_reason_does_not_rank_a_pleasure_above_its_rule:
  shows "\<exists>(regulated::bool \<Rightarrow> bool) conforming mustRestrain (worth::bool \<Rightarrow> nat).
    (\<forall>a. mustRestrain a \<longleftrightarrow> regulated a \<and> \<not> conforming a) \<and>
    mustRestrain False \<and> conforming True \<and> \<not> mustRestrain True \<and> worth False < worth True"
  by (rule exI[of _ Not], rule exI[of _ id], rule exI[of _ Not],
    rule exI[of _ "\<lambda>k. if k then 2 else 1"]) simp

lemma the_psalm_and_the_choice_of_honour_supply_counterexamples_to_universal_bodily_priority:
  assumes "spiritual word" "spiritual honour" "bodily honey" "bodily pleasure"
    "preferred word honey" "preferred honour pleasure" "\<And>a b. preferred a b \<Longrightarrow> \<not> preferred b a"
  shows "(\<exists>g. spiritual g \<and> bodily honey \<and> preferred g honey) \<and> (\<exists>g. spiritual g \<and> bodily pleasure \<and> preferred g pleasure) \<and>
    \<not> (\<forall>b s. bodily b \<longrightarrow> spiritual s \<longrightarrow> preferred b s)"
  using assms by blast

end
