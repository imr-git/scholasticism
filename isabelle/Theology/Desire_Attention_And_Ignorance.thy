theory Desire_Attention_And_Ignorance
  imports Force_Consent_And_Fear
begin

lemma the_common_genus_of_passion_does_not_transfer_the_effect_of_fear_to_desire:
  fixes fear desire :: "'passion"
    and passion directedToGood repugnant :: "'passion \<Rightarrow> bool"
  assumes commonKind: "passion fear \<and> passion desire"
    and evil: "repugnant fear"
    and good: "directedToGood desire"
    and suitable: "(\<forall> p. directedToGood p \<longrightarrow> \<not> repugnant p)"
  shows "passion fear \<and> passion desire \<and> repugnant fear \<and> \<not> repugnant desire \<and> \<not> ((\<forall> p. passion p \<longrightarrow> repugnant p))"
using assms by blast

lemma a_reversal_of_an_earlier_resolution_differs_from_a_present_refusal:
  fixes earlier now :: "'time"
    and object :: "'good"
    and wants rejects :: "'time \<Rightarrow> 'good \<Rightarrow> bool"
  assumes resolution: "rejects earlier object"
    and change: "wants now object"
    and opposition: "(\<forall> t g. rejects t g \<longrightarrow> \<not> wants t g)"
  shows "\<not> wants earlier object \<and> \<not> rejects now object \<and> earlier \<noteq> now"
proof -
  have old: "\<not> wants earlier object" using opposition resolution by blast
  have fresh: "\<not> rejects now object" using change opposition by blast
  have separate: "earlier \<noteq> now" using change old by auto
  with old fresh show ?thesis by blast
qed

lemma the_marks_of_the_involuntary_in_damascene_exclude_the_described_case_of_desire:
  fixes a :: "'act"
    and involuntary sorrow pardonOrPity :: "'act \<Rightarrow> bool"
  assumes damascene: "(\<forall> x. involuntary x \<longrightarrow> sorrow x \<and> pardonOrPity x)"
    and enjoyment: "\<not> sorrow a"
    and noTitle: "\<not> pardonOrPity a"
  shows "\<not> involuntary a \<and> \<not> (sorrow a \<or> pardonOrPity a)"
using assms by blast

lemma desire_that_inclines_present_willing_excludes_opposition_under_that_description:
  fixes a :: "'act"
    and desired inclined opposed involuntary :: "'act \<Rightarrow> bool"
  assumes attraction: "(\<forall> x. desired x \<longrightarrow> inclined x)"
    and agreement: "(\<forall> x. inclined x \<longrightarrow> \<not> opposed x)"
    and contrary: "(\<forall> x. involuntary x \<longrightarrow> opposed x)"
    and desire: "desired a"
  shows "inclined a \<and> \<not> involuntary a"
proof -
  have effect: "\<not> involuntary a" by (rule concupiscence_inclines_toward_the_object[where desired=desired and inclined=inclined and againstWill=opposed and involuntary=involuntary, OF attraction agreement contrary desire])
  with attraction desire show ?thesis by blast
qed

lemma total_loss_of_rational_use_differs_from_the_omission_of_an_available_consideration:
  fixes lost distracted :: "'time"
    and reason voluntary involuntary due possible attending attributable :: "'time \<Rightarrow> bool"
  assumes total: "\<not> reason lost"
    and willRule: "(\<forall> t. voluntary t \<longrightarrow> reason t)"
    and oppositeRule: "(\<forall> t. involuntary t \<longrightarrow> reason t)"
    and occasion: "due distracted"
    and capacity: "possible distracted"
    and absent: "\<not> attending distracted"
    and omissions: "(\<forall> t. due t \<longrightarrow> possible t \<longrightarrow> \<not> attending t \<longrightarrow> attributable t)"
  shows "(\<not> voluntary lost \<and> \<not> involuntary lost) \<and> attributable distracted \<and> \<not> attending distracted"
proof -
  have omission: "attributable distracted \<and> \<not> (\<forall>t. attributable t \<longrightarrow> attending t)"
    by (rule the_opportunity_for_consideration_can_make_inattention_itself_imputable[where occasion=distracted and due=due and possible=possible and attending=attending and attributable=attributable, OF occasion capacity absent omissions])
  then show ?thesis using total willRule oppositeRule absent by blast
qed

lemma ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn:
  fixes occasion :: "'time"
    and due possible learns attributable :: "'time \<Rightarrow> bool"
    and unqualifiedExcuse :: "'time \<Rightarrow> bool"
  assumes office: "due occasion"
    and able: "possible occasion"
    and neglect: "\<not> learns occasion"
    and omissions: "(\<forall> t. due t \<longrightarrow> possible t \<longrightarrow> \<not> learns t \<longrightarrow> attributable t)"
    and noExcuse: "(\<forall> t. attributable t \<longrightarrow> \<not> unqualifiedExcuse t)"
  shows "attributable occasion \<and> \<not> unqualifiedExcuse occasion"
proof -
  have omission: "attributable occasion \<and> \<not> (\<forall>t. attributable t \<longrightarrow> learns t)"
    by (rule the_opportunity_for_consideration_can_make_inattention_itself_imputable[where occasion=occasion and due=due and possible=possible and attending=learns and attributable=attributable, OF office able neglect omissions])
  with noExcuse show ?thesis by blast
qed

lemma an_error_of_election_need_not_make_the_fault_involuntary_without_qualification:
  fixes act :: "'act"
    and sin error avoidable involuntary :: "'act \<Rightarrow> bool"
  assumes instanceA: "sin act"
    and proverb: "(\<forall> a. sin a \<longrightarrow> error a)"
    and omission: "avoidable act"
    and attribution: "(\<forall> a. avoidable a \<longrightarrow> \<not> involuntary a)"
  shows "(sin act \<and> error act \<and> \<not> involuntary act) \<and> \<not> ((\<forall> a. error a \<longrightarrow> involuntary a))"
using assms by blast

lemma an_unknown_description_can_be_nonvoluntary_without_being_repugnant_to_the_will:
  fixes circumstance :: "'description"
    and known actuallyWilled wouldChoose opposed :: "'description \<Rightarrow> bool"
  assumes ignorant: "\<not> known circumstance"
    and knowledge: "(\<forall> d. actuallyWilled d \<longrightarrow> known d)"
    and unchanged: "wouldChoose circumstance"
    and agreement: "(\<forall> d. wouldChoose d \<longrightarrow> \<not> opposed d)"
  shows "\<not> actuallyWilled circumstance \<and> \<not> opposed circumstance \<and> \<not> ((\<forall> d. \<not> actuallyWilled d \<longrightarrow> opposed d))"
using assms by blast

lemma affected_ignorance_can_be_sought_for_exculpation_or_to_avoid_restraint:
  fixes a :: "'agent"
    and seeksExcuse avoidsRestraint choosesIgnorance voluntary :: "'agent \<Rightarrow> bool"
  assumes motive: "seeksExcuse a \<or> avoidsRestraint a"
    and pretext: "(\<forall> p. seeksExcuse p \<longrightarrow> choosesIgnorance p)"
    and license: "(\<forall> p. avoidsRestraint p \<longrightarrow> choosesIgnorance p)"
    and elicited: "(\<forall> p. choosesIgnorance p \<longrightarrow> voluntary p)"
  shows "choosesIgnorance a \<and> voluntary a"
using assms by blast

lemma the_same_counterfactual_refusal_can_accompany_voluntary_or_inculpable_ignorance:
  fixes negligent diligent :: "'agent"
    and wouldProceed voluntaryIgnorance causalIgnorance involuntarySimply involuntaryInARespect :: "'agent \<Rightarrow> bool"
  assumes contrast: "\<not> wouldProceed negligent \<and> \<not> wouldProceed diligent"
    and voluntary: "voluntaryIgnorance negligent"
    and innocent: "\<not> voluntaryIgnorance diligent"
    and causal: "causalIgnorance negligent \<and> causalIgnorance diligent"
    and antecedent: "(\<forall> p. causalIgnorance p \<longrightarrow> \<not> voluntaryIgnorance p \<longrightarrow> \<not> wouldProceed p \<longrightarrow> involuntarySimply p)"
    and consequent: "(\<forall> p. causalIgnorance p \<longrightarrow> voluntaryIgnorance p \<longrightarrow> \<not> wouldProceed p \<longrightarrow> involuntaryInARespect p \<and> \<not> involuntarySimply p)"
  shows "(involuntaryInARespect negligent \<and> \<not> involuntarySimply negligent) \<and> involuntarySimply diligent \<and> \<not> ((\<forall> p. \<not> wouldProceed p \<longrightarrow> involuntarySimply p))"
using assms by blast

datatype ignorance_encounter = AcceptsKnowing | AvoidsKnowledge | NeglectsInquiry | DulyInvestigates

definition would_proceed :: "ignorance_encounter \<Rightarrow> bool \<Rightarrow> bool" where
  "would_proceed e informed \<longleftrightarrow> \<not> informed \<or> e = AcceptsKnowing"

definition answerable_for_ignorance :: "ignorance_encounter \<Rightarrow> bool" where
  "answerable_for_ignorance e \<longleftrightarrow> e = AvoidsKnowledge \<or> e = NeglectsInquiry"

definition involuntary_through_ignorance :: "ignorance_encounter \<Rightarrow> bool" where
  "involuntary_through_ignorance e \<longleftrightarrow>
    would_proceed e False \<noteq> would_proceed e True \<and> \<not> answerable_for_ignorance e"

lemma varying_information_and_attribution_separates_four_cases_of_ignorance:
  "would_proceed e False \<and> (would_proceed e True \<longleftrightarrow> e = AcceptsKnowing) \<and>
    (involuntary_through_ignorance e \<longleftrightarrow> e = DulyInvestigates)"
  by (cases e; simp add: would_proceed_def involuntary_through_ignorance_def answerable_for_ignorance_def)

lemma universal_pardon_for_ignorance_would_follow_only_from_an_unrestricted_excuse:
  fixes a :: "'act"
    and ignorant involuntary meritsPardon :: "'act \<Rightarrow> bool"
  assumes ignorance: "ignorant a"
    and withoutPardon: "\<not> meritsPardon a"
    and damascene: "(\<forall> x. involuntary x \<longrightarrow> meritsPardon x)"
  shows "\<not> ((\<forall> x. ignorant x \<longrightarrow> involuntary x))"
using assms by blast

end
