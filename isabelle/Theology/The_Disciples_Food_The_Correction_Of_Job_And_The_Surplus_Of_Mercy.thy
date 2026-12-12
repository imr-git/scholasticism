theory The_Disciples_Food_The_Correction_Of_Job_And_The_Surplus_Of_Mercy
  imports Moral_Gifts
begin

lemma ranking_gifts_above_cardinal_virtues_does_not_by_itself_assign_a_sermon_to_an_audience:
  fixes unites receptive rational :: "'h \<Rightarrow> bool" and higher :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and advanced :: "'p \<Rightarrow> bool" and fits :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
  assumes u: "unites faith" and d: "receptive gift" and r: "rational cardinal"
    and governs: "\<forall>x y. unites x \<longrightarrow> receptive y \<longrightarrow> higher x y"
    and elevates: "\<forall>x y. receptive x \<longrightarrow> rational y \<longrightarrow> higher x y"
    and formation: "advanced student" and pedagogy: "\<And>h. higher h cardinal \<Longrightarrow> advanced student \<Longrightarrow> fits h student"
  shows "(advanced student \<and> fits gift student) \<and> (\<exists>alternate :: 'h \<Rightarrow> 'p \<Rightarrow> bool. higher gift cardinal \<and> \<not> alternate gift student)"
proof -
  have rank: "higher faith gift \<and> higher gift cardinal"
    by (rule gifts_are_intermediate_in_two_comparisons[where unitesToMover=unites and fitsHigherMover=receptive and followsReason=rational and superior=higher and theology=faith and gift=gift and acquired=cardinal], fact+)
  have counter: "\<exists>alternate :: 'h \<Rightarrow> 'p \<Rightarrow> bool. higher gift cardinal \<and> \<not> alternate gift student"
    using rank by (rule_tac x="\<lambda>_ _. False" in exI, simp)
  show ?thesis using formation pedagogy rank counter by blast
qed

lemma doing_the_will_of_the_sender_can_satisfy_a_disciple_still_in_need_of_bread:
  fixes obeys spirituallyFed needsBread :: "'p \<Rightarrow> bool"
  assumes "spirituallyFed christ \<and> obeys christ" "obeys disciple" "\<And>p. obeys p \<Longrightarrow> spirituallyFed p" "needsBread disciple"
  shows "(spirituallyFed disciple \<and> needsBread disciple) \<and> \<not> (\<forall>p. spirituallyFed p \<longrightarrow> \<not> needsBread p) \<and> (spirituallyFed christ \<and> obeys christ)"
  using assms by blast

lemma receiving_correction_can_be_read_under_mourning_without_making_all_sorrow_a_divine_rebuke:
  fixes corrected accepts grieves :: "'p \<Rightarrow> bool"
  assumes "corrected learner" "accepts learner" "\<And>p. corrected p \<Longrightarrow> accepts p \<Longrightarrow> grieves p" "grieves mourner \<and> \<not> corrected mourner"
  shows "(corrected learner \<and> grieves learner) \<and> \<not> (\<forall>p. grieves p \<longrightarrow> corrected p) \<and> learner \<noteq> mourner"
  using assms by blast

lemma the_distinct_qualifications_of_lukes_four_promises_refute_four_temporal_requirements:
  fixes saysBlessed wealth fed cheerful favored hatedForSon :: "'p \<Rightarrow> bool"
  assumes "saysBlessed poor \<and> \<not> wealth poor" "saysBlessed hungry \<and> \<not> fed hungry"
    "saysBlessed mourning \<and> \<not> cheerful mourning" "hatedForSon persecuted \<and> \<not> favored persecuted"
    "\<And>p. hatedForSon p \<Longrightarrow> saysBlessed p"
  shows "(\<not> (\<forall>p. saysBlessed p \<longrightarrow> wealth p) \<and> \<not> (\<forall>p. saysBlessed p \<longrightarrow> fed p)) \<and>
    (\<not> (\<forall>p. saysBlessed p \<longrightarrow> cheerful p) \<and> \<not> (\<forall>p. saysBlessed p \<longrightarrow> favored p))"
  using assms by blast

lemma a_gift_may_exceed_what_was_merited_or_anticipated_even_where_desire_is_satisfied:
  shows "(\<exists>deserved wanted received :: nat. wanted = received \<and> deserved < received) \<and>
    (\<exists>deserved wanted received :: nat. deserved = received \<and> wanted < received) \<and>
    \<not> (\<forall>deserved wanted received :: nat. wanted \<le> received \<longrightarrow> deserved < received \<or> wanted < received)"
proof -
  have more: "(1::nat) < 2" by simp
  have first: "\<exists>d w r::nat. w = r \<and> d < r" using more by metis
  have second: "\<exists>d w r::nat. d = r \<and> w < r" using more by metis
  have neither: "\<not> (\<forall>d w r::nat. w \<le> r \<longrightarrow> d < r \<or> w < r)" using le_refl less_irrefl by blast
  show ?thesis using first second neither by blast
qed

end
