theory The_Titles_Under_Which_Something_Is_Owed
  imports Moral_Virtue_Species Justice_As_Virtue Justice_And_Proportion
begin

lemma religion_piety_and_gratitude_can_share_a_generic_due_while_differing_in_pairs:
  fixes renders :: "'v \<Rightarrow> bool" and title :: "'v \<Rightarrow> 't"
  assumes worship: "renders religion" and honor: "renders piety" and thanks: "renders gratitude"
    and dp: "title religion \<noteq> title piety" and dg: "title religion \<noteq> title gratitude" and pg: "title piety \<noteq> title gratitude"
  shows "(renders religion \<and> renders piety \<and> renders gratitude) \<and>
    (religion \<noteq> piety \<and> religion \<noteq> gratitude \<and> piety \<noteq> gratitude) \<and> \<not> (\<exists>v. \<forall>h. renders h \<longrightarrow> h = v)"
proof -
  have family: "renders piety \<and> renders gratitude \<and> piety \<noteq> gratitude"
    by (rule a_common_due_admits_distinct_titles[where rendersDue=renders and title=title and piety=piety and gratitude=gratitude, OF honor thanks pg])
  show ?thesis using family worship dp dg by metis
qed

lemma strict_justice_and_the_broader_rendering_of_a_due_have_different_extensions:
  fixes renders equivalent strict :: "'a \<Rightarrow> bool"
  assumes criterion: "\<forall>a. strict a = (renders a \<and> equivalent a)" and exchange: "renders payment \<and> equivalent payment"
    and filial: "renders honor \<and> \<not> equivalent honor"
  shows "(strict payment \<and> renders honor \<and> \<not> strict honor) \<and> (\<forall>a. strict a \<longrightarrow> renders a) \<and> \<not> (\<forall>a. renders a \<longrightarrow> strict a)"
  using assms by blast

lemma one_act_of_a_commanded_virtue_can_serve_legal_justice_under_a_distinct_end:
  fixes endOf :: "'v \<Rightarrow> 'e" and elicits commands :: "'v \<Rightarrow> 'a \<Rightarrow> bool" and serves :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes acts: "elicits particular a" and command: "commands legal a" and direction: "\<forall>v x. commands v x \<longrightarrow> serves x (endOf v)"
    and ends: "endOf legal \<noteq> endOf particular"
  shows "(\<exists>x. elicits particular x \<and> commands legal x \<and> serves x (endOf legal)) \<and> legal \<noteq> particular"
proof -
  have distinct: "legal \<noteq> particular" by (rule generality_of_direction_need_not_be_identity_of_every_habit[where formalEnd=endOf and legalJustice=legal and particularVirtue=particular, OF ends])
  show ?thesis using distinct acts command direction by blast
qed

lemma different_goods_can_be_exchanged_under_one_title_of_equivalent_restitution:
  fixes goods :: "'a \<Rightarrow> 'g" and title :: "'a \<Rightarrow> 't"
  assumes different: "goods first \<noteq> goods second" and one: "title first = equivalent" and two: "title second = equivalent"
  shows "(first \<noteq> second \<and> title first = title second) \<and> \<not> (\<forall>x y. title x = title y \<longrightarrow> goods x = goods y)"
  using assms by metis

lemma the_later_distinction_of_distribution_and_exchange_uses_the_direction_of_the_due:
  fixes origin :: "'r \<Rightarrow> 'g" and renders :: "'r \<Rightarrow> bool"
  assumes whole: "origin distribution = commonStock" and part: "origin exchange = privateGoods" and different: "commonStock \<noteq> privateGoods"
    and both: "renders distribution \<and> renders exchange"
  shows "(renders distribution \<and> renders exchange) \<and> distribution \<noteq> exchange \<and> \<not> (\<forall>x y. renders x \<longrightarrow> renders y \<longrightarrow> x = y)"
proof -
  have distinction: "distribution \<noteq> exchange" by (rule distribution_and_exchange_have_different_directions_between_part_and_whole[where origin=origin and distribution=distribution and exchange=exchange and commonStock=commonStock and privateHolding=privateGoods, OF whole part different])
  show ?thesis using distinction both by blast
qed

end
