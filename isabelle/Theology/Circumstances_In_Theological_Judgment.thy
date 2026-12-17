theory Circumstances_In_Theological_Judgment
  imports Circumstances_And_Their_Subject Desire_Attention_And_Ignorance Moral_Goodness
begin

lemma a_relational_description_can_change_with_the_comparison_while_its_subject_remains_fixed:
  fixes subject matching other :: "nat"
  assumes equalSize: "subject = matching"
    and differs: "matching \<noteq> other"
  shows "subject = matching \<and> subject \<noteq> other \<and> \<not> ((\<forall> n. subject = matching \<longrightarrow> subject = n))"
proof -
  have unequal: "subject \<noteq> other" using equalSize differs by simp
  then show ?thesis using equalSize by blast
qed

lemma unbounded_incidental_details_are_compatible_with_a_bounded_field_of_relevant_conditions:
  fixes limit :: "nat"
  shows "((\<exists> k. k \<le> limit)) \<and> ((\<forall> n. (\<exists> k. n < k \<and> \<not> k \<le> limit)))"
proof
  show "\<exists>k. k \<le> limit" by blast
  show "\<forall>n. \<exists>k. n < k \<and> \<not> k \<le> limit"
  proof
    fix n show "\<exists>k. n < k \<and> \<not> k \<le> limit" by (rule exI[where x="Suc (max n limit)"]) (simp add: max_def)
  qed
qed

lemma persuading_and_judging_about_one_circumstance_are_different_offices:
  fixes c :: "'condition"
    and mean estimation penalty :: "'condition \<Rightarrow> bool"
    and moral rhetorical civic theology :: "'condition \<Rightarrow> bool"
  assumes virtue: "mean c"
    and argument: "estimation c"
    and sentence: "penalty c"
    and moralOffice: "(\<forall> x. mean x \<longrightarrow> moral x)"
    and speech: "(\<forall> x. estimation x \<longrightarrow> rhetorical x)"
    and judge: "(\<forall> x. estimation x \<longrightarrow> civic x)"
    and divineOffice: "(\<forall> x. mean x \<longrightarrow> penalty x \<longrightarrow> theology x)"
  shows "(moral c \<and> rhetorical c \<and> civic c \<and> theology c) \<and> \<not> ((\<forall> x. rhetorical x \<longrightarrow> \<not> theology x))"
using assms by blast

lemma a_missing_due_condition_can_matter_to_the_end_and_to_the_goodness_of_one_act:
  fixes a :: "'act"
    and c :: "'condition"
    and measure affectsEnd theological :: "'condition \<Rightarrow> bool"
    and fitting entire :: "'act \<Rightarrow> bool"
    and required observed :: "'act \<Rightarrow> 'condition \<Rightarrow> bool"
  assumes due: "measure c"
    and proportion: "(\<forall> k. measure k \<longrightarrow> affectsEnd k)"
    and discipline: "(\<forall> k. affectsEnd k \<longrightarrow> theological k)"
    and objectFits: "fitting a"
    and needed: "required a c"
    and missing: "\<not> observed a c"
    and fullness: "(\<forall> x k. entire x \<longrightarrow> required x k \<longrightarrow> observed x k)"
  shows "theological c \<and> fitting a \<and> \<not> entire a"
proof -
  have relevant: "theological c" by (rule circumstances_relevant_to_theology[where circumstance=c and determinesProportion=measure and affectsEndJudgment=affectsEnd and relevant=theological, OF due proportion discipline])
  have distinction: "fitting a \<and> \<not> entire a" by (rule circumstance_can_spoil_an_objectively_fitting_act[where a=a and missing=c and fittingObject=fitting and entirelyGood=entire and required=required and observed=observed, OF objectFits needed missing fullness])
  from relevant distinction show ?thesis by blast
qed

lemma the_two_agents_who_would_stop_if_informed_do_not_both_incur_an_unqualified_excuse:
  "(\<not> would_proceed NeglectsInquiry True \<and> \<not> would_proceed DulyInvestigates True) \<and>
   involuntary_through_ignorance DulyInvestigates \<and> \<not> involuntary_through_ignorance NeglectsInquiry"
  using varying_information_and_attribution_separates_four_cases_of_ignorance[where e=DulyInvestigates]
    varying_information_and_attribution_separates_four_cases_of_ignorance[where e=NeglectsInquiry]
  by simp

lemma the_attribution_of_merit_or_demerit_requires_the_voluntary_condition:
  fixes a :: "'act"
    and involuntary voluntary merit demerit :: "'act \<Rightarrow> bool"
  assumes excusing: "involuntary a"
    and opposition: "(\<forall> x. involuntary x \<longrightarrow> \<not> voluntary x)"
    and reward: "(\<forall> x. merit x \<longrightarrow> voluntary x)"
    and blame: "(\<forall> x. demerit x \<longrightarrow> voluntary x)"
  shows "\<not> merit a \<and> \<not> demerit a"
using assms by blast

end
