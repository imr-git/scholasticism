theory The_Root_The_Promise_And_The_Order_Of_The_Acts
  imports Moral_Theological_Virtues The_Good_And_The_Person_Who_Helps
begin

lemma simultaneous_infusion_and_reverse_priority_in_perfection_are_compatible_with_the_order_of_acts:
  fixes begins outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool" and infusion :: "'v \<Rightarrow> 't"
  assumes a: "begins faith hope" and b: "begins hope charity"
    and tr: "\<forall>x y z. begins x y \<longrightarrow> begins y z \<longrightarrow> begins x z"
    and form: "outranks charity faith \<and> outranks charity hope"
    and gift: "infusion faith = infusion hope \<and> infusion hope = infusion charity"
  shows "(begins faith charity \<and> outranks charity faith \<and> outranks charity hope) \<and>
    infusion faith = infusion charity \<and> \<not> (\<forall>x y. begins x y \<longrightarrow> infusion x \<noteq> infusion y)"
proof -
  have result: "begins faith charity \<and> outranks charity faith \<and> outranks charity hope"
    by (rule generation_and_perfection_have_different_orders[where generatedEarlier=begins and morePerfect=outranks
      and faith=faith and hope=hope and charity=charity, OF a b tr form])
  show ?thesis using result gift a by metis
qed

lemma charity_can_give_form_to_a_later_perfection_without_being_the_first_act_in_generation:
  fixes formedBy :: "'v \<Rightarrow> 'v \<Rightarrow> bool" and timing :: "'v \<Rightarrow> nat"
  assumes "formedBy faith charity \<and> formedBy hope charity" "timing faith < timing hope" "timing hope < timing charity"
  shows "(formedBy faith charity \<and> formedBy hope charity \<and> timing faith < timing charity) \<and>
    \<not> (\<forall>v r. formedBy v r \<longrightarrow> timing r < timing v)"
  using assms by (meson less_asym less_trans)

lemma a_person_can_hope_for_future_merits_before_possessing_the_merits_presupposed_by_formed_hope:
  fixes hasMerit expectsMerit hasCharity hopes :: "'p \<Rightarrow> bool"
  assumes "expectsMerit early \<and> \<not> hasMerit early \<and> \<not> hasCharity early"
    "\<forall>p. expectsMerit p \<longrightarrow> hopes p" "hasMerit mature \<and> hasCharity mature" "\<forall>p. hasMerit p \<longrightarrow> hasCharity p \<longrightarrow> hopes p"
  shows "(hopes early \<and> hopes mature \<and> \<not> hasMerit early) \<and> \<not> (\<forall>p. hopes p \<longrightarrow> hasCharity p)"
  using assms by blast

lemma love_for_the_expected_helper_can_strengthen_a_hope_that_already_presupposes_love_of_the_good:
  fixes hopesFor lovesGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and relies lovesHelper :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and expectsAid :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool" and initial later :: nat
  assumes hopeful: "hopesFor p g" and aid: "expectsAid p helper g" and attraction: "\<forall>x y. hopesFor x y \<longrightarrow> lovesGood x y"
    and trust: "\<forall>x z y. hopesFor x y \<longrightarrow> expectsAid x z y \<longrightarrow> relies x z"
    and regard: "\<forall>x z. relies x z \<longrightarrow> lovesHelper x z" and increase: "lovesHelper p helper \<longrightarrow> initial < later"
  shows "(lovesGood p g \<and> lovesHelper p helper) \<and> initial < later \<and> \<not> later \<le> initial"
proof -
  have result: "(lovesGood p g \<and> lovesHelper p helper) \<and> (relies p helper \<and> hopesFor p g)"
    by (rule loving_the_hoped_for_good_and_coming_to_love_the_helper_are_compatible[where hopesFor=hopesFor and lovesGood=lovesGood and relies=relies and lovesHelper=lovesHelper and expectsAid=expectsAid and p=p and helper=helper and g=g, OF hopeful aid attraction trust regard])
  show ?thesis using result increase by auto
qed

end
