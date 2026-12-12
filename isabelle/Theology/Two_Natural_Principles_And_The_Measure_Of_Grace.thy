theory Two_Natural_Principles_And_The_Measure_Of_Grace
  imports Moral_Virtue_Division Moral_Theological_Virtues
begin

lemma a_habit_can_fall_under_the_intellectual_division_and_share_its_matter_with_character:
  fixes human intellectual moral practical :: "'h \<Rightarrow> bool" and faculty :: "'h \<Rightarrow> 'p"
  assumes scope: "\<forall>h. human h \<longrightarrow> faculty h = reason \<or> faculty h = appetite"
    and rational: "\<forall>h. faculty h = reason \<longrightarrow> intellectual h" and appetitive: "\<forall>h. faculty h = appetite \<longrightarrow> moral h"
    and virtue: "human prudence" and judges: "faculty prudence = reason"
    and field: "practical prudence \<and> practical character" and different: "\<not> moral prudence"
  shows "(intellectual prudence \<or> moral prudence) \<and> intellectual prudence \<and>
    (practical character \<and> \<not> (\<forall>h. practical h \<longrightarrow> moral h))"
proof -
  have classified: "intellectual prudence \<or> moral prudence" by (rule two_principles_classify_human_virtue[where virtue=human and faculty=faculty and reason=reason and appetite=appetite and intellectual=intellectual and moral=moral and h=prudence, OF virtue scope rational appetitive])
  show ?thesis by (rule conjI[OF classified]) (use rational judges field different in auto)
qed

lemma resisting_a_disordered_movement_does_not_establish_a_fully_formed_appetite:
  fixes stands excess harmony complete :: "'p \<Rightarrow> bool"
  assumes holds: "stands strong" and struggle: "excess strong"
    and formation: "\<forall>p. harmony p \<longrightarrow> \<not> excess p" and both: "\<forall>p. complete p \<longrightarrow> stands p \<and> harmony p"
  shows "(stands strong \<and> \<not> harmony strong \<and> \<not> complete strong) \<and> \<not> (\<forall>p. stands p \<longrightarrow> complete p)"
  using assms by auto

lemma the_principal_agents_excellence_cannot_supply_the_missing_disposition_of_an_instrument:
  fixes skilled :: "'a \<Rightarrow> bool" and fit :: "'i \<Rightarrow> bool" and perfect :: "'a \<Rightarrow> 'i \<Rightarrow> bool"
  assumes expert: "skilled maker" and success: "perfect maker good" and broken: "\<not> fit poor"
    and needs: "\<forall>a i. perfect a i \<longrightarrow> skilled a \<and> fit i"
  shows "(fit good \<and> good \<noteq> poor) \<and> (skilled maker \<and> \<not> perfect maker poor) \<and> \<not> (\<forall>a i. skilled a \<longrightarrow> perfect a i)"
  using assms by auto

lemma the_gift_for_a_supernatural_end_requires_a_principle_beyond_the_natural_measure:
  fixes natural :: "'p \<Rightarrow> bool" and directs :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and withinNature :: "'g \<Rightarrow> bool"
  assumes participation: "\<not> withinNature beatitude" and proportion: "\<forall>p g. natural p \<longrightarrow> directs p g \<longrightarrow> withinNature g"
    and gift: "\<exists>p. directs p beatitude"
  shows "(\<exists>p. directs p beatitude \<and> \<not> natural p) \<and> \<not> (\<forall>p. directs p beatitude \<longrightarrow> natural p)"
proof -
  have added: "\<exists>p. directs p beatitude \<and> \<not> natural p"
    by (rule supernatural_end_requires_a_superadded_principle[where natural=natural and directs=directs and withinNature=withinNature and beatitude=beatitude, OF participation proportion gift])
  show ?thesis using added by blast
qed

end
