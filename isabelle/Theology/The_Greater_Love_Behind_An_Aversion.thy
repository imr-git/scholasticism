theory The_Greater_Love_Behind_An_Aversion
  imports Moral_Hatred
begin

lemma aversion_to_pain_can_outweigh_pleasure_while_bounded_by_its_own_love_of_preservation:
  fixes force :: "'a \<Rightarrow> nat"
  assumes thisCause: "causes preservation aversion" and bound: "\<forall>l h. causes l h \<longrightarrow> \<not> force l < force h"
    and comparison: "force pleasure < force aversion"
  shows "force pleasure < force preservation \<and> \<not> force preservation < force aversion \<and> pleasure \<noteq> preservation"
proof -
  have origin: "\<forall>h. h = aversion \<longrightarrow> (\<exists>l. l = preservation \<and> causes l h)" using thisCause by auto
  have result: "\<exists>l. l = preservation \<and> \<not> force l < force aversion"
    by (rule hatred_cannot_exceed_its_own_causal_love[where hatred="\<lambda>h. h = aversion" and love="\<lambda>l. l = preservation"
      and causes=causes and stronger="\<lambda>a b. force b < force a" and h=aversion, OF origin bound refl])
  from result have "\<not> force preservation < force aversion" by blast
  with comparison show ?thesis by auto
qed

lemma a_smaller_new_change_can_be_more_conspicuous_than_a_greater_established_state:
  shows "\<exists>(settled :: bool \<Rightarrow> nat) (emerging :: bool \<Rightarrow> nat).
    emerging True < settled True \<and> settled False = settled True \<and> emerging False < emerging True \<and>
    settled True - settled False < emerging True - emerging False"
  by (rule exI[of _ "\<lambda>_::bool. 4::nat"], rule exI[of _ "\<lambda>t. if t then 3::nat else 1"]) simp

lemma when_aversion_overcomes_affection_for_a_friend_a_stronger_self_love_can_still_explain_it:
  fixes friendship aversion selfLove :: nat
  assumes "friendship < aversion" "aversion \<le> selfLove"
  shows "friendship < selfLove \<and> \<not> selfLove < aversion \<and> friendship \<noteq> selfLove"
  using assms by auto

lemma the_strict_comparison_requires_the_order_of_the_end_beyond_the_bound_on_an_effect:
  fixes strength :: "'m \<Rightarrow> nat"
  assumes "serves retreat endward" "\<And>a b. serves a b \<Longrightarrow> strength a < strength b"
  shows "(strength retreat \<le> strength endward \<and> strength retreat < strength endward) \<and>
    (\<exists>(m :: nat) (n :: nat). m \<le> n \<and> \<not> m < n)"
proof -
  have "strength retreat < strength endward" using assms by blast
  then show ?thesis by auto
qed


end
