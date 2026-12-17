theory Deliberation_Human_And_Divine
  imports Moral_Counsel Aquinas_Knowledge
begin

lemma inquiry_into_a_doubtful_practical_particular_is_a_proper_kind_of_inquiry:
  fixes decision speculation :: "'matter"
    and chosen judged doubtful investigated practical counsel :: "'matter \<Rightarrow> bool"
  assumes decisions: "(\<forall> x. chosen x \<longrightarrow> judged x)"
    and questions: "(\<forall> x. judged x \<longrightarrow> doubtful x \<longrightarrow> investigated x)"
    and doubt: "doubtful decision"
    and selects: "chosen decision"
    and action: "practical decision"
    and domain: "(\<forall> x. counsel x \<longleftrightarrow> investigated x \<and> practical x)"
    and other: "investigated speculation \<and> \<not> practical speculation"
  shows "counsel decision \<and> ((\<forall> x. counsel x \<longrightarrow> investigated x)) \<and> \<not> ((\<forall> x. investigated x \<longrightarrow> counsel x))"
proof -
  have s: "investigated decision" by (rule uncertainty_calls_for_inquiry[where chosen=chosen and judged=judged and uncertain=doubtful and investigated=investigated and g=decision, OF decisions questions doubt selects])
  with domain action other show ?thesis by blast
qed

lemma the_wills_end_can_move_rational_inquiry_about_what_the_agent_wants_to_do:
  fixes inquiry decision :: "'act"
    and reason will :: "'faculty"
    and elicits motivates orders :: "'faculty \<Rightarrow> 'act \<Rightarrow> bool"
    and plan :: "'project"
    and seeks examines :: "'act \<Rightarrow> 'project \<Rightarrow> bool"
  assumes search: "elicits reason inquiry \<and> examines inquiry plan"
    and desire: "motivates will inquiry \<and> seeks decision plan"
    and choice: "elicits will decision \<and> orders reason decision"
    and principal: "(\<forall> u v a. elicits u a \<longrightarrow> elicits v a \<longrightarrow> u = v)"
    and distinct: "reason \<noteq> will"
  shows "(examines inquiry plan \<and> seeks decision plan) \<and> (motivates will inquiry \<and> \<not> elicits will inquiry) \<and> (orders reason decision \<and> \<not> elicits reason decision)"
using assms by metis

lemma the_counsel_of_the_divine_will_can_signify_certainty_without_a_prior_search:
  fixes effect inCause unknown inferred certain :: "'effect \<Rightarrow> bool"
    and work :: "'effect"
  assumes immediate: "(\<forall> x. effect x \<longrightarrow> inCause x)"
    and known: "(\<forall> x. inCause x \<longrightarrow> \<not> unknown x)"
    and learning: "(\<forall> x. inferred x \<longrightarrow> unknown x)"
    and assured: "(\<forall> x. inCause x \<longrightarrow> certain x)"
    and created: "effect work"
  shows "(certain work \<and> \<not> inferred work) \<and> \<not> ((\<forall> x. certain x \<longrightarrow> inferred x))"
proof -
  have all: "\<forall> x. effect x \<longrightarrow> \<not> inferred x" by (rule immediate_knowledge_excludes_discourse[where knownInCause=inCause and previouslyUnknown=unknown, OF immediate known learning])
  with assured immediate created show ?thesis by blast
qed

lemma what_is_settled_for_the_person_giving_counsel_can_remain_uncertain_to_its_recipient:
  fixes giver hearer :: "'person"
    and matter :: "'matter"
    and sure :: "'person \<Rightarrow> 'matter \<Rightarrow> bool"
    and advises commands :: "'person \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes settled: "sure giver matter"
    and unsettled: "\<not> sure hearer matter"
    and pauline: "advises giver matter \<and> \<not> commands giver matter"
  shows "giver \<noteq> hearer \<and> \<not> ((\<forall> x y m. advises x m \<longrightarrow> sure y m)) \<and> \<not> ((\<forall> x m. advises x m \<longrightarrow> commands x m))"
using assms by metis

lemma one_inquiry_can_presuppose_as_an_end_the_operation_another_inquiry_calls_into_question:
  fixes first second :: "'inquiry"
    and operation :: "'object"
    and assumesEnd proposes debates :: "'inquiry \<Rightarrow> 'object \<Rightarrow> bool"
    and humanAct :: "'object \<Rightarrow> bool"
  assumes fixed: "assumesEnd first operation"
    and subordinate: "proposes second operation"
    and settled: "(\<forall> r g. assumesEnd r g \<longrightarrow> \<not> debates r g)"
    and openIssue: "(\<forall> r g. proposes r g \<longrightarrow> debates r g)"
    and act: "humanAct operation"
  shows "(\<not> debates first operation \<and> debates second operation \<and> first \<noteq> second) \<and> \<not> ((\<forall> r g. humanAct g \<longrightarrow> debates r g)) \<and> \<not> assumesEnd second operation"
proof -
  have h: "\<not> debates first operation \<and> debates second operation \<and> first \<noteq> second" by (rule counsel_is_relative_to_an_end[where assumesEnd=assumesEnd and considersMeans=proposes and queries=debates, OF fixed subordinate settled openIssue])
  with settled act show ?thesis by blast
qed

end
