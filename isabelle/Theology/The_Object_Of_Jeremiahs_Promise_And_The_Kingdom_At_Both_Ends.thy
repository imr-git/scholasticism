theory The_Object_Of_Jeremiahs_Promise_And_The_Kingdom_At_Both_Ends
  imports The_Seven_Offices_And_The_Wisdom_That_Directs_Fear
begin

definition gift_at :: "nat \<Rightarrow> gift_kind option" where
  "gift_at i = (if i < 7 then Some ([FearGift,PietyGift,KnowledgeGift,FortitudeGift,CounselGift,UnderstandingGift,WisdomGift] ! i) else None)"

definition kingdom_at :: "nat \<Rightarrow> bool" where
  "kingdom_at i = (i = 0 \<or> i = 7)"

lemma jeremiahs_common_knowledge_of_god_does_not_state_universal_knowledge_of_every_object:
  shows "\<exists>(knows :: bool \<Rightarrow> bool \<Rightarrow> bool) lord other. (\<forall>p. knows p lord) \<and> lord \<noteq> other \<and> (\<exists>p. \<not> knows p other) \<and> \<not> (\<forall>p obj. knows p obj)"
  by (rule exI[where x="\<lambda>p obj. obj"], rule exI[where x=True], rule exI[where x=False], auto)

lemma the_kingdom_promised_at_both_ends_of_the_beatitudes_does_not_assign_an_eighth_gift:
  shows "(\<forall>i<8. (gift_at i \<noteq> None) \<longleftrightarrow> i < 7) \<and> gift_at 0 = Some FearGift \<and> gift_at 6 = Some WisdomGift \<and> gift_at 7 = None
    \<and> (kingdom_at 0 \<and> kingdom_at 7) \<and> \<not> (\<forall>i<8. \<forall>j<8. kingdom_at i \<longrightarrow> kingdom_at j \<longrightarrow> gift_at i = gift_at j)"
proof -
  have finite: "\<forall>i<8. (gift_at i \<noteq> None) \<longleftrightarrow> i < 7" by (simp add: gift_at_def)
  have unequal: "gift_at 0 \<noteq> gift_at 7" by (simp add: gift_at_def)
  have ends: "kingdom_at 0 \<and> kingdom_at 7" by (simp add: kingdom_at_def)
  have first: "gift_at 0 = Some FearGift" by (simp add: gift_at_def)
  have seventh: "gift_at 6 = Some WisdomGift" by (simp add: gift_at_def numeral_eq_Suc)
  have eighth: "gift_at 7 = None" by (simp add: gift_at_def)
  have no: "\<not> (\<forall>i<8. \<forall>j<8. kingdom_at i \<longrightarrow> kingdom_at j \<longrightarrow> gift_at i = gift_at j)"
  proof
    assume all: "\<forall>i<8. \<forall>j<8. kingdom_at i \<longrightarrow> kingdom_at j \<longrightarrow> gift_at i = gift_at j"
    have zero: "(0::nat) < 8" and seven: "(7::nat) < 8" by simp_all
    from all have "kingdom_at 0 \<longrightarrow> kingdom_at 7 \<longrightarrow> gift_at 0 = gift_at 7"
      using zero seven by (metis lessThan_iff bspec)
    with unequal ends show False by blast
  qed
  show ?thesis using finite first seventh eighth ends no by blast
qed

lemma a_power_ready_for_divine_motion_cannot_supply_its_own_missing_principle_of_union:
  fixes follows united faith hope charity prepared :: "'p \<Rightarrow> bool"
  assumes contact: "\<And>p. follows p \<Longrightarrow> united p" and roots: "\<And>p. united p \<Longrightarrow> faith p \<and> hope p \<and> charity p"
    and ready: "prepared p" and missing: "\<not> charity p"
  shows "(prepared p \<and> \<not> follows p) \<and> \<not> (\<forall>x. prepared x \<longrightarrow> follows x)"
  using the_union_presupposed_by_divine_motion_has_an_asymmetric_role[where follows=follows and united=united and faith=faith and hope=hope and charity=charity] contact roots ready missing by blast

end
