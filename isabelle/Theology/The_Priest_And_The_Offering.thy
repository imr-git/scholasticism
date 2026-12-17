theory The_Priest_And_The_Offering
  imports Priesthood_Of_Christ
begin

lemma a_reversal_of_rank_between_glory_and_passibility_requires_distinct_respects:
  fixes glory passibility :: "'respect"
    and christ angel :: "'person"
    and higher :: "'respect \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fullness: "higher glory christ angel"
    and lowered: "higher passibility angel christ"
    and asymmetry: "(\<forall> r x y. higher r x y \<longrightarrow> \<not> higher r y x)"
  shows "glory \<noteq> passibility \<and> \<not> ((\<forall> r. higher r angel christ))"
proof -
  have no: "\<not> higher glory angel christ" using fullness asymmetry by blast
  have different: "glory \<noteq> passibility" using no lowered by auto
  then show ?thesis using no by blast
qed

lemma a_different_tribal_descent_marks_a_difference_between_figure_and_fulfilment:
  fixes priest christ :: "'person"
    and tribe :: "'person \<Rightarrow> 'tribe"
    and figures :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes figure: "figures priest christ"
    and differentLine: "tribe priest \<noteq> tribe christ"
  shows "priest \<noteq> christ \<and> \<not> ((\<forall> x y. figures x y \<longrightarrow> tribe x = tribe y))"
proof -
  have different: "priest \<noteq> christ" using differentLine by auto
  then show ?thesis using differentLine figure by blast
qed

lemma the_distribution_of_offices_between_moses_and_aaron_need_not_restrict_the_head:
  fixes moses aaron christ :: "'person"
    and law priest king :: "'office"
    and holds :: "'person \<Rightarrow> 'office \<Rightarrow> bool"
  assumes legislator: "holds moses law"
    and aaronic: "holds aaron priest"
    and distinct: "moses \<noteq> aaron"
    and fulness: "(\<forall> item. item = law \<or> item = priest \<or> item = king \<longrightarrow> holds christ item)"
  shows "(holds moses law \<and> holds aaron priest \<and> moses \<noteq> aaron) \<and> (holds christ law \<and> holds christ priest \<and> holds christ king) \<and> \<not> ((\<forall> p. holds p law \<longrightarrow> \<not> holds p priest))"
using assms by blast

lemma the_high_priest_named_in_hebrews_has_both_directions_of_mediation:
  fixes christ god people :: "'person"
    and mediates :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and highPriest priest :: "'person \<Rightarrow> bool"
  assumes hebrews: "highPriest christ"
    and gift: "mediates christ god people"
    and reconciliation: "mediates christ people god"
    and office: "(\<forall> p. mediates p god people \<longrightarrow> mediates p people god \<longrightarrow> priest p)"
    and different: "god \<noteq> people"
  shows "(highPriest christ \<and> priest christ) \<and> ((\<exists> p. mediates p god people \<and> mediates p people god)) \<and> god \<noteq> people"
proof -
  have both: "priest christ \<and> (god, people) \<noteq> (people, god)"
    by (rule the_two_directions_of_priestly_mediation[where christ=christ and god=god and people=people and mediates=mediates and priest=priest]; use gift reconciliation office different in blast)
  then show ?thesis using hebrews gift reconciliation different by blast
qed

lemma offering_oneself_and_being_the_efficient_agent_of_ones_death_are_distinct_predications:
  fixes christ :: "'person"
    and offers causesDeath :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and willing :: "'person \<Rightarrow> bool"
  assumes acceptance: "willing christ"
    and selfGift: "(\<forall> p. willing p \<longrightarrow> offers p p)"
    and distinctAgency: "\<not> causesDeath christ christ"
  shows "offers christ christ \<and> \<not> ((\<forall> p q. offers p q \<longrightarrow> causesDeath p q))"
using assms by blast

lemma the_moral_description_of_an_offering_depends_on_whose_intention_is_examined:
  fixes other willing :: "'person"
    and event :: "'event"
    and involved offers wrongful :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
  assumes both: "involved other event \<and> involved willing event"
    and sin: "wrongful other event"
    and noOffering: "\<not> offers other event"
    and voluntary: "offers willing event"
  shows "(wrongful other event \<and> \<not> offers other event) \<and> offers willing event \<and> other \<noteq> willing \<and> \<not> ((\<forall> p q e. involved p e \<longrightarrow> involved q e \<longrightarrow> (offers p e \<longleftrightarrow> offers q e)))"
proof -
  have different: "other \<noteq> willing" using noOffering voluntary by auto
  from both sin noOffering voluntary different show ?thesis by blast
qed

lemma a_visible_oblation_has_sacrificial_significance_through_its_order_to_an_inward_offering:
  fixes v :: "'visible"
    and heart :: "'inward"
    and signifies :: "'visible \<Rightarrow> 'inward \<Rightarrow> bool"
    and offered :: "'visible \<Rightarrow> bool"
    and turned :: "'inward \<Rightarrow> bool"
    and sacrifice :: "'visible \<Rightarrow> bool"
  assumes presented: "offered v"
    and sign: "signifies v heart"
    and psalm: "turned heart"
    and augustine: "(\<forall> x. offered x \<longrightarrow> ((\<exists> h. signifies x h \<and> turned h)) \<longrightarrow> sacrifice x)"
  shows "sacrifice v \<and> ((\<exists> h. signifies v h \<and> turned h))"
using assms by blast

lemma remission_peace_and_union_can_have_one_common_offering:
  assumes p: "serves offering Remission" and g: "serves offering Peace" and u: "serves offering Union"
  shows "\<exists>item. \<forall>e f. serves item e \<and> serves item f"
proof -
  have every: "\<forall>e. serves offering e" by (rule one_offering_serves_each_of_the_three_sacrificial_ends[where offering=offering and serves=serves, OF p g u])
  then show ?thesis by blast
qed

lemma holiness_from_the_beginning_and_consecration_as_an_actual_offering_have_different_temporal_conditions:
  fixes passion :: "nat"
    and holy offered sanctifiedAsVictim :: "nat \<Rightarrow> bool"
  assumes fromFirst: "(\<forall> t. holy t)"
    and later: "0 < passion"
    and actualOblation: "(\<forall> t. offered t \<longleftrightarrow> t = passion)"
    and sacrificialSense: "(\<forall> t. sanctifiedAsVictim t \<longleftrightarrow> holy t \<and> offered t)"
  shows "(holy 0 \<and> \<not> sanctifiedAsVictim 0) \<and> (holy passion \<and> sanctifiedAsVictim passion) \<and> \<not> ((\<forall> t. holy t \<longrightarrow> sanctifiedAsVictim t))"
proof -
  have diff: "0 \<noteq> passion" using later by arith
  have no: "\<not> sanctifiedAsVictim 0" using diff actualOblation sacrificialSense by blast
  have act: "sanctifiedAsVictim passion" using actualOblation sacrificialSense fromFirst by blast
  with no fromFirst show ?thesis by blast
qed

end
