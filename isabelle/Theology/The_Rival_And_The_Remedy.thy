theory The_Rival_And_The_Remedy
  imports Moral_Delight_Causes The_Rival_Potter_And_The_Admired_Singer
begin

lemma the_same_craft_can_ground_pleasure_even_when_competition_defeats_unqualified_welcome:
  fixes has :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and united benevolent obstructs resents competes gladAsLike rejectsAsRival :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes shared: "has p craft \<and> has q craft"
    and unity: "\<forall>x y f. has x f \<longrightarrow> has y f \<longrightarrow> united x y"
    and kinship: "\<forall>x y. united x y \<longrightarrow> benevolent x y"
    and loss: "obstructs q p" and feeling: "\<And>x y. obstructs y x \<Longrightarrow> resents x y"
    and competition: "competes p q" and pleasure: "\<forall>x y. united x y \<longrightarrow> gladAsLike x y"
    and trade: "\<forall>x y. competes x y \<longrightarrow> obstructs y x" and aversion: "\<forall>x y. obstructs y x \<longrightarrow> rejectsAsRival x y"
  shows "(benevolent p q \<and> resents p q) \<and> (gladAsLike p q \<and> rejectsAsRival p q) \<and>
    \<not> (\<forall>x y. gladAsLike x y \<longrightarrow> \<not> rejectsAsRival x y)"
proof -
  have good: "(benevolent p q \<and> resents p q) \<and> \<not> (\<forall>x y. benevolent x y \<longrightarrow> \<not> resents x y)"
    by (rule the_rival_potters_can_have_a_ground_of_goodwill_and_a_distinct_ground_of_quarrel[where one=p and other=q and craft=craft and has=has and united=united and disposed=benevolent and obstructs=obstructs and resents=resents, OF shared unity kinship loss feeling])
  have similar: "united p q" using shared unity by blast
  have rival: "gladAsLike p q \<and> rejectsAsRival p q"
    by (rule likeness_and_competition[where p=p and q=q and like=united and competes=competes and agreeableAsLike=gladAsLike and obstructs="\<lambda>x y. obstructs y x" and unwelcomeAsRival=rejectsAsRival, OF similar competition pleasure trade aversion])
  from good rival show ?thesis by blast
qed

lemma the_same_kind_of_portion_can_first_restore_a_measure_and_then_exceed_it:
  "\<exists>need portion::nat. 0 < portion \<and> portion = need \<and> need < portion + portion \<and>
    \<not> (\<forall>k. 0 < k \<longrightarrow> k * portion \<le> need)"
proof (rule exI[of _ 2], rule exI[of _ 2])
  have witness: "\<not> (\<forall>k::nat. 0 < k \<longrightarrow> k * 2 \<le> 2)"
  proof
    assume all: "\<forall>k::nat. 0 < k \<longrightarrow> k * 2 \<le> 2"
    from all[rule_format, of 2] show False by simp
  qed
  from witness show "0 < (2::nat) \<and> (2::nat) = 2 \<and> (2::nat) < 2+2 \<and> \<not> (\<forall>k::nat. 0 < k \<longrightarrow> k*2 \<le> 2)" by simp
qed

lemma a_pleasure_can_contrariate_the_affliction_and_suit_the_person_in_affliction:
  assumes "suffers p" "opposedToDistress relief" "restores p relief"
    "\<And>x a. restores x a \<Longrightarrow> suits x a" "\<And>x a. suffers x \<Longrightarrow> suits x a \<Longrightarrow> seeks x a"
  shows "(opposedToDistress relief \<and> suits p relief \<and> seeks p relief) \<and> \<not> (\<forall>x a. opposedToDistress a \<longrightarrow> \<not> suits x a)"
  using assms by blast

lemma ruling_and_being_ruled_can_differ_in_rank_while_sharing_an_activity:
  "\<exists>(rank::bool \<Rightarrow> nat) (participates::bool \<Rightarrow> bool) benefits pleasedByService.
    rank False < rank True \<and> (participates True \<and> participates False) \<and>
    (benefits True \<and> pleasedByService True) \<and> \<not> (\<forall>x y. participates x \<longrightarrow> participates y \<longrightarrow> rank x = rank y)"
  by (rule exI[of _ "\<lambda>p. if p then 1 else 0"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma a_remedy_preferred_during_distress_supplies_no_fixed_ranking_of_bodily_and_intellectual_pleasures:
  "\<exists>(distressed::bool \<Rightarrow> bool) (bodily::bool \<Rightarrow> nat) intellectual.
    (distressed False \<and> intellectual False < bodily False) \<and>
    (\<not> distressed True \<and> bodily True < intellectual True) \<and> \<not> (\<forall>p. intellectual p \<le> bodily p)"
  by (rule exI[of _ Not], rule exI[of _ "\<lambda>p. if p then 1 else 2"], rule exI[of _ "\<lambda>p. if p then 3 else 1"]) (simp add: all_bool_eq ex_bool_eq)

end
