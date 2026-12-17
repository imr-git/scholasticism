theory What_The_Incarnation_Prologues_Presuppose
  imports Integral_Humanity Head_And_Members Human_Knowledge Aquinas_TertiaNativity
begin

lemma assumption_of_the_integral_parts_reaches_the_rational_soul_of_this_body:
  assumes flesh: "flesh body" and species: "\<And>b. flesh b \<Longrightarrow> \<exists>s. forms s b \<and> human s"
    and difference: "\<And>s. human s \<Longrightarrow> rational s"
    and integral: "\<And>s. forms s body \<Longrightarrow> rational s \<Longrightarrow> assumed s"
  shows "\<exists>s. forms s body \<and> rational s \<and> assumed s"
proof -
  from specifically_human_flesh_requires_a_rational_soul[where human_flesh=flesh and b=body and forms=forms and human_soul=human and rational=rational, OF flesh species difference]
  obtain s where "forms s body" "rational s" by blast
  then show ?thesis using integral by blast
qed

lemma personal_grace_and_its_effect_in_a_member_need_not_require_two_gifts:
  assumes own: "perfects grace" and full: "eminent grace"
    and spread: "\<And>g. perfects g \<Longrightarrow> eminent g \<Longrightarrow> \<forall>m. gives g m"
  shows "\<not> (\<forall>g h. perfects g \<longrightarrow> gives h member \<longrightarrow> g \<noteq> h)"
proof -
  from one_habit_with_personal_and_communicative_effects[where perfects=perfects and g=grace and eminent=eminent and gives=gives, OF own full spread]
  obtain g where "perfects g" "\<forall>m. gives g m" by blast
  then show ?thesis by blast
qed

lemma the_created_soul_is_a_counterexample_to_identifying_vision_with_comprehension:
  assumes human: "created soul" and vision: "sees soul"
    and finite: "\<forall>s. created s \<longrightarrow> \<not> unlimited s" and adequate: "\<forall>s. comprehends s \<longrightarrow> unlimited s"
    and divine: "comprehends god"
  shows "sees soul \<and> soul \<noteq> god \<and> \<not> (\<forall>s. sees s \<longrightarrow> comprehends s)"
  using seeing_the_essence_without_comprehending_it[where created=created and sees=sees and comprehends=comprehends and unlimited=unlimited and christ=soul, OF human vision finite adequate] divine by auto

lemma counting_nativities_by_person_alone_identifies_distinct_origins:
  assumes father: "subject eternal = son" and mary: "subject temporal = son"
    and two: "eternal \<noteq> temporal"
  shows "\<not> (\<forall>x y. subject x = subject y \<longrightarrow> x = y)"
  using two_origins_can_have_one_and_the_same_personal_subject[where subjectOf=subject and eternal=eternal and temporal=temporal and son=son, OF father mary two] by blast

end
