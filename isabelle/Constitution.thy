theory Constitution
  imports Main
begin

text \<open>In the regress arguments below, well-foundedness formalizes the premise
  that resolution into intrinsic constituents must terminate.\<close>

lemma terminal_constituent:
  fixes earlier :: "('a \<times> 'a) set"
  assumes order: "wf earlier" and member: "of_kind start"
  shows "\<exists>x. of_kind x \<and> \<not> (\<exists>y. (y,x) \<in> earlier \<and> of_kind y)"
proof -
  have "of_kind start \<longrightarrow> (\<exists>x. of_kind x \<and> \<not> (\<exists>y. (y,x) \<in> earlier \<and> of_kind y))"
    using order by (induction start rule: wf_induct_rule) blast
  with member show ?thesis by blast
qed

text \<open>DM II.3, paragraph 8. The proposed constituent for common being
  would itself have to be determinate. Parity would renew the demand for a
  constituent at every step.\<close>
theorem no_distinct_component_required_for_being:
  fixes part :: "('a \<times> 'a) set"
  assumes order: "wf part" and actual: "determinate substance"
      and parity: "split_required \<Longrightarrow> \<forall>x. determinate x \<longrightarrow>
        (\<exists>y. (y,x) \<in> part \<and> determinate y)"
  shows "\<not> split_required"
  using terminal_constituent[where of_kind=determinate and start=substance, OF order actual]
    parity by blast

text \<open>DM IV.1, paragraphs 8--12. A further positive unifier would itself
  be a being. Thus some being has unity without such an addition.\<close>
theorem unity_without_a_further_positive_unifier:
  fixes unifies :: "('a \<times> 'a) set"
  assumes order: "wf unifies" and member: "real_being a"
      and positive: "\<And>u x. (u,x) \<in> unifies \<Longrightarrow> real_being u"
  shows "\<exists>x. real_being x \<and> \<not> (\<exists>u. (u,x) \<in> unifies)"
  using terminal_constituent[where of_kind=real_being and start=a, OF order member]
    positive by blast

end
