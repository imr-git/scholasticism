theory Approved_Means_And_The_Final_Verdict
  imports Lombard_Consent_And_Free_Judgment_Arguments Moral_Consent
begin

lemma simple_willing_of_the_end_and_consent_to_the_operation_can_ground_one_another_in_only_one_order:
  fixes act pleasure lastEnd :: "'good"
    and consents settled means ultimate willed :: "'good \<Rightarrow> bool"
    and forSake :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes counseled: "(\<forall> g. consents g \<longrightarrow> settled g)"
    and relation: "(\<forall> g. settled g \<longrightarrow> means g)"
    and finality: "(\<forall> g. ultimate g \<longrightarrow> \<not> means g)"
    and last: "ultimate lastEnd \<and> willed lastEnd"
    and indulgence: "consents act \<and> forSake act pleasure"
    and motive: "(\<forall> x y. forSake x y \<longrightarrow> willed y)"
  shows "(willed lastEnd \<and> \<not> consents lastEnd) \<and> (means act \<and> willed pleasure) \<and> \<not> ((\<forall> g. willed g \<longrightarrow> consents g))"
proof -
  have no: "\<not> consents lastEnd" by (rule consent_follows_counsel_about_means[where consented=consents and determinedByCounsel=settled and means=means and ultimate=ultimate, OF counseled relation finality last[THEN conjunct1]])
  with assms show ?thesis by blast
qed

lemma several_acceptable_means_can_receive_consent_while_only_one_receives_preference:
  fixes first second :: "'course"
    and fits pleases consented selected :: "'course \<Rightarrow> bool"
  assumes approval: "(\<forall> c. fits c \<longrightarrow> pleases c \<longrightarrow> consented c)"
    and firstGood: "fits first \<and> pleases first"
    and secondGood: "fits second \<and> pleases second"
    and chosen: "selected first"
    and single: "(\<forall> x y. selected x \<longrightarrow> selected y \<longrightarrow> x = y)"
    and distinct: "first \<noteq> second"
  shows "(consented first \<and> selected first) \<and> (consented second \<and> \<not> selected second) \<and> \<not> ((\<forall> c. consented c \<longrightarrow> selected c))"
using assms by blast

lemma when_one_course_alone_pleases_a_single_response_can_have_both_descriptions:
  fixes good :: "'course"
    and target :: "'response \<Rightarrow> 'course"
    and decision :: "'response"
    and pleases :: "'course \<Rightarrow> bool"
    and approved preferred :: "'response \<Rightarrow> bool"
    and ranks :: "'response \<Rightarrow> 'course \<Rightarrow> 'course \<Rightarrow> bool"
  assumes uniqueGood: "(\<forall> c. pleases c \<longleftrightarrow> c = good)"
    and targetGood: "target decision = good"
    and approval: "(\<forall> a. approved a \<longleftrightarrow> pleases (target a))"
    and preference: "(\<forall> a. preferred a \<longleftrightarrow> pleases (target a) \<and> ((\<forall> c. \<not> pleases c \<longrightarrow> ranks a (target a) c)))"
    and rejectsOthers: "(\<forall> c. c \<noteq> good \<longrightarrow> ranks decision good c)"
  shows "approved decision \<and> preferred decision \<and> ((\<forall> c. \<not> pleases c \<longrightarrow> c \<noteq> target decision))"
using assms by metis

lemma final_consent_to_act_requires_completion_of_the_review_still_available_to_higher_reason:
  fixes pending resolved :: "'decision"
    and finalConsent finalVerdict reviewOpen recommended releases higherAssent :: "'decision \<Rightarrow> bool"
  assumes consent: "(\<forall> d. finalConsent d \<longrightarrow> finalVerdict d)"
    and hierarchy: "(\<forall> d. reviewOpen d \<longrightarrow> \<not> finalVerdict d)"
    and awaits: "reviewOpen pending \<and> recommended pending"
    and acts: "releases resolved"
    and authority: "(\<forall> d. releases d \<longrightarrow> higherAssent d)"
  shows "(recommended pending \<and> \<not> finalConsent pending) \<and> higherAssent resolved \<and> \<not> ((\<forall> d. recommended d \<longrightarrow> finalConsent d))"
proof -
  have no: "\<not> finalConsent pending" by (rule final_consent_requires_higher_reason[where finalConsent=finalConsent and finalVerdict=finalVerdict and divineReviewOpen=reviewOpen and a=pending, OF consent hierarchy awaits[THEN conjunct1]])
  with assms show ?thesis by blast
qed

lemma thinking_as_an_act_and_thinking_toward_another_action_are_reviewed_under_different_offices:
  fixes higher lower :: "'office"
    and bearer :: "'office \<Rightarrow> 'mind"
    and eternal :: "'office \<Rightarrow> bool"
    and asAct asMeans :: "'respect"
    and reviews :: "'respect \<Rightarrow> 'office"
  assumes sameMind: "bearer higher = bearer lower"
    and higherNorm: "eternal higher"
    and lowerNorm: "\<not> eternal lower"
    and consideredInItself: "reviews asAct = higher"
    and subordinate: "reviews asMeans = lower"
  shows "(reviews asAct \<noteq> reviews asMeans \<and> bearer (reviews asAct) = bearer (reviews asMeans)) \<and> asAct \<noteq> asMeans"
proof -
  have h: "higher \<noteq> lower \<and> bearer higher = bearer lower" by (rule distinct_offices_of_one_reason_do_not_require_two_rational_souls[where attendsEternal=eternal, OF sameMind higherNorm lowerNorm])
  with consideredInItself subordinate show ?thesis by metis
qed

lemma several_powers_can_execute_voluntary_operations_under_a_single_consenter:
  fixes first second :: "'act"
    and will :: "'power"
    and executor authorizer :: "'act \<Rightarrow> 'power"
    and voluntary :: "'act \<Rightarrow> bool"
  assumes oneWill: "authorizer first = will \<and> authorizer second = will"
    and denomination: "(\<forall> a. authorizer a = will \<longrightarrow> voluntary a)"
    and distinct: "executor first \<noteq> executor second"
  shows "(voluntary first \<and> voluntary second) \<and> \<not> ((\<forall> a. voluntary a \<longrightarrow> executor a = authorizer a))"
using assms by metis

lemma temporal_motivation_for_an_action_can_coexist_with_the_higher_offices_failure_to_dissent:
  fixes acting idle :: "'case"
    and decided temporal higherMotive veto :: "'case \<Rightarrow> bool"
  assumes exampleAct: "decided acting \<and> temporal acting \<and> \<not> higherMotive acting"
    and governance: "(\<forall> w. decided w \<longrightarrow> \<not> veto w)"
    and unsettled: "\<not> veto idle \<and> \<not> decided idle"
  shows "(decided acting \<and> temporal acting \<and> \<not> veto acting) \<and> \<not> ((\<forall> w. decided w \<longrightarrow> higherMotive w)) \<and> \<not> ((\<forall> w. \<not> veto w \<longrightarrow> decided w))"
using assms by blast

lemma consent_depends_on_counsel_which_in_turn_presupposes_desire_for_the_apprehended_end:
  fixes apprehend desire inquiry approval :: "'act"
    and precedes :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes presentation: "precedes apprehend desire"
    and motive: "precedes desire inquiry"
    and application: "precedes inquiry approval"
    and transitive: "(\<forall> a b c. precedes a b \<longrightarrow> precedes b c \<longrightarrow> precedes a c)"
    and asymmetry: "(\<forall> a b. precedes a b \<longrightarrow> \<not> precedes b a)"
  shows "(precedes apprehend approval \<and> precedes desire approval) \<and> \<not> precedes inquiry desire \<and> desire \<noteq> approval"
using assms by metis

end
