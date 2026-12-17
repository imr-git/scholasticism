theory Scriptural_Witnesses_To_The_First_Advent
  imports Fittingness_Of_Incarnation
begin

lemma johns_promise_to_believers_identifies_a_saving_way_without_exhausting_divine_power:
  fixes incarnation alternate :: "'way"
    and receives saved :: "'person \<Rightarrow> bool"
    and diesWithoutLife :: "'person \<Rightarrow> bool"
    and person :: "'person"
    and restores :: "'way \<Rightarrow> bool"
    and asFitting :: "'way \<Rightarrow> 'way \<Rightarrow> bool"
  assumes gift: "restores incarnation"
    and promise: "(\<forall> x. receives x \<longrightarrow> saved x \<and> \<not> diesWithoutLife x)"
    and believer: "receives person"
    and other: "restores alternate"
    and distinct: "alternate \<noteq> incarnation"
    and ordering: "(\<forall> w. restores w \<longrightarrow> asFitting incarnation w)"
  shows "(saved person \<and> \<not> diesWithoutLife person) \<and> (restores incarnation \<and> ((\<forall> w. restores w \<longrightarrow> asFitting incarnation w))) \<and> \<not> ((\<forall> w. restores w \<longrightarrow> w = incarnation))"
proof -
  have cmp: "\<And>w. restores w \<Longrightarrow> asFitting incarnation w" using ordering by blast
  have h: "(restores incarnation \<and> (\<forall> w. restores w \<longrightarrow> asFitting incarnation w)) \<and> \<not> (\<forall> w. restores w \<longrightarrow> w = incarnation)"
    by (rule best_remedy_can_have_an_alternative[where restores=restores and inc=incarnation and other=alternate and at_least=asFitting, OF gift other distinct cmp])
  with believer promise show ?thesis by blast
qed

lemma a_worldwide_remedy_can_include_personal_faults_even_when_the_common_fault_has_priority:
  fixes inherited personal :: "'fault"
    and agent other :: "'person"
    and reaches :: "'fault \<Rightarrow> 'person \<Rightarrow> bool"
    and sufficient :: "'fault \<Rightarrow> bool"
    and moreExtensive :: "'fault \<Rightarrow> 'fault \<Rightarrow> bool"
    and sharedDegree particularDegree :: "nat"
  assumes world: "(\<forall> x. reaches inherited x)"
    and individual: "(\<forall> x. reaches personal x \<longrightarrow> x = agent)"
    and another: "other \<noteq> agent"
    and greaterVoluntariness: "sharedDegree < particularDegree"
    and both: "sufficient inherited \<and> sufficient personal"
    and extent: "(\<forall> x y. ((\<forall> u. reaches y u \<longrightarrow> reaches x u)) \<longrightarrow> ((\<exists> u. reaches x u \<and> \<not> reaches y u)) \<longrightarrow> moreExtensive x y)"
  shows "(inherited \<noteq> personal \<and> moreExtensive inherited personal \<and> sharedDegree < particularDegree) \<and> \<not> ((\<forall> f. sufficient f \<longrightarrow> f = inherited))"
proof -
  have ext: "\<And>u. reaches inherited u" using world by blast
  have ind: "\<And>u. reaches personal u \<Longrightarrow> u = agent" using individual by blast
  have h: "(\<forall> u. reaches personal u \<longrightarrow> reaches inherited u) \<and> (\<exists> u. reaches inherited u \<and> \<not> reaches personal u) \<and> sharedDegree < particularDegree"
    by (rule priority_by_extent_with_greater_personal_intensity[where inherited="reaches inherited" and actual="reaches personal", OF ext ind another greaterVoluntariness])
  with extent both show ?thesis by metis
qed

lemma the_fullness_of_time_identifies_the_sent_son_with_the_appointed_time_after_preparation:
  fixes fall preparation advent appointed glory :: "nat"
    and fitting :: "nat \<Rightarrow> bool"
  assumes fullness: "advent = appointed"
    and wisdom: "fitting appointed"
    and learning: "fall < preparation"
    and ready: "preparation \<le> advent"
    and precedesGlory: "advent < glory"
  shows "fitting advent \<and> fall < appointed \<and> appointed \<noteq> fall \<and> appointed < glory"
proof -
  have h: "fall < advent \<and> advent < glory \<and> advent \<noteq> fall \<and> advent \<noteq> glory"
    by (rule preparation_and_completion_bound_the_advent[OF learning ready precedesGlory])
  with wisdom fullness show ?thesis by simp
qed

lemma a_manifestation_with_years_still_to_come_cannot_be_deferred_until_the_last_year:
  fixes event lastYear :: "nat"
    and manifest :: "nat \<Rightarrow> bool"
  assumes madeKnown: "manifest event"
    and laterYear: "(\<exists> t. event < t \<and> t \<le> lastYear)"
  shows "((\<exists> y. manifest y \<and> y < lastYear)) \<and> event \<noteq> lastYear"
proof -
  have earlier: "event < lastYear" by (rule faith_after_the_event_requires_time_to_remain[OF laterYear])
  with madeKnown show ?thesis by auto
qed

end
