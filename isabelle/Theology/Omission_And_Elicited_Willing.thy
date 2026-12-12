theory Omission_And_Elicited_Willing
  imports Origins_Of_Voluntary_Motion
begin

lemma a_failure_to_steer_can_be_attributed_without_a_positive_act_of_steering:
  fixes pilot :: "'person"
    and wreck :: "'event"
    and canPrevent duty throughOmission liable :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and steers :: "'person \<Rightarrow> bool"
  assumes able: "canPrevent pilot wreck"
    and appointed: "duty pilot wreck"
    and cause: "throughOmission pilot wreck"
    and idle: "\<not> steers pilot"
    and attribution: "(\<forall> p e. canPrevent p e \<longrightarrow> duty p e \<longrightarrow> throughOmission p e \<longrightarrow> liable p e)"
  shows "liable pilot wreck \<and> \<not> ((\<forall> p e. liable p e \<longrightarrow> steers p))"
proof -
  have indirect: "liable pilot wreck \<and> \<not> steers pilot"
    by (rule omission_imputable_without_positive_act[where canPrevent=canPrevent and duty=duty and occursThroughOmission=throughOmission and liable=liable and positiveAct=steers and pilot=pilot and wreck=wreck, OF able appointed cause idle attribution])
  then show ?thesis by blast
qed

lemma inability_and_absence_of_office_each_defeat_attribution_through_negligence:
  fixes bystander officer :: "'person"
    and able entrusted neglect :: "'person \<Rightarrow> bool"
  assumes necessary: "(\<forall> p. neglect p \<longrightarrow> able p \<and> entrusted p)"
    and available: "able bystander"
    and outsider: "\<not> entrusted bystander"
    and commission: "entrusted officer"
    and incapacity: "\<not> able officer"
  shows "(able bystander \<and> \<not> neglect bystander) \<and> (entrusted officer \<and> \<not> neglect officer)"
using assms by blast

datatype reading_attitude = WillsToRead | WillsToRefrain | Suspends

lemma a_positive_refusal_and_a_suspension_are_two_ways_of_not_willing_to_read:
  shows "WillsToRefrain \<noteq> WillsToRead \<and> Suspends \<noteq> WillsToRead \<and> Suspends \<noteq> WillsToRefrain"
by simp

lemma control_over_willing_and_refraining_extends_to_the_omitted_exercise:
  fixes perform abstain will suspend :: "'course"
    and controlled voluntary :: "'course \<Rightarrow> bool"
  assumes outward: "controlled perform \<and> controlled abstain"
    and inward: "controlled will \<and> controlled suspend"
    and criterion: "(\<forall> c. controlled c \<longrightarrow> voluntary c)"
  shows "(voluntary perform \<and> voluntary abstain) \<and> (voluntary will \<and> voluntary suspend)"
using assms by blast

lemma the_opportunity_for_consideration_can_make_inattention_itself_imputable:
  fixes occasion :: "'time"
    and due possible attending attributable :: "'time \<Rightarrow> bool"
  assumes timely: "due occasion"
    and power: "possible occasion"
    and omission: "\<not> attending occasion"
    and ruleOmit: "(\<forall> t. due t \<longrightarrow> possible t \<longrightarrow> \<not> attending t \<longrightarrow> attributable t)"
  shows "attributable occasion \<and> \<not> ((\<forall> t. attributable t \<longrightarrow> attending t))"
using assms by blast

lemma restraint_of_an_executive_power_can_leave_the_elicited_command_intact:
  fixes willing walking :: "'act"
    and elicited inclined forced blocked executes :: "'act \<Rightarrow> bool"
    and commands :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes will: "elicited willing"
    and command: "commands willing walking"
    and restraint: "blocked walking"
    and impediment: "(\<forall> x. blocked x \<longrightarrow> \<not> executes x)"
    and source: "(\<forall> x. elicited x \<longrightarrow> inclined x)"
    and violence: "(\<forall> x. forced x \<longrightarrow> \<not> inclined x)"
  shows "commands willing walking \<and> \<not> forced willing \<and> \<not> executes walking"
proof -
  have unforced: "\<not> forced willing" by (rule elicited_willing_excludes_coercion[where elicited=elicited and fromInclination=inclined and violent=forced, OF source violence will])
  with command restraint impediment show ?thesis by blast
qed

lemma the_turning_of_the_kings_heart_can_move_the_will_without_coercing_its_act:
  fixes turn :: "'act"
    and movedByGod elicited inclined forced :: "'act \<Rightarrow> bool"
  assumes proverb: "movedByGod turn"
    and willing: "elicited turn"
    and source: "(\<forall> x. elicited x \<longrightarrow> inclined x)"
    and violence: "(\<forall> x. forced x \<longrightarrow> \<not> inclined x)"
  shows "movedByGod turn \<and> \<not> ((\<forall> x. movedByGod x \<longrightarrow> forced x))"
proof -
  have unforced: "\<not> forced turn" by (rule elicited_willing_excludes_coercion[where elicited=elicited and fromInclination=inclined and violent=forced, OF source violence willing])
  with proverb show ?thesis by blast
qed

lemma passive_reception_of_a_fitting_change_defeats_the_general_rule_from_passivity_to_force:
  fixes change :: "'change"
    and received fits forced :: "'change \<Rightarrow> bool"
  assumes patient: "received change"
    and apt: "fits change"
    and contrary: "(\<forall> c. forced c \<longrightarrow> \<not> fits c)"
  shows "received change \<and> \<not> forced change \<and> \<not> ((\<forall> c. received c \<longrightarrow> forced c))"
using assms by blast

lemma an_apparent_good_can_explain_a_willing_opposed_to_rational_nature:
  fixes object :: "'good"
    and passion habit appearsGood rationallyFitting pursued :: "'good \<Rightarrow> bool"
  assumes condition: "passion object \<or> habit object"
    and passionate: "(\<forall> g. passion g \<longrightarrow> appearsGood g)"
    and habitual: "(\<forall> g. habit g \<longrightarrow> appearsGood g)"
    and choice: "pursued object"
    and disorder: "\<not> rationallyFitting object"
  shows "(appearsGood object \<and> pursued object) \<and> \<not> rationallyFitting object \<and> \<not> ((\<forall> g. appearsGood g \<longrightarrow> rationallyFitting g))"
using assms by blast

lemma augustines_exclusion_of_necessity_blocks_the_inference_to_compulsion:
  fixes willed forced necessary :: "'act \<Rightarrow> bool"
  assumes augustine: "(\<forall> a. willed a \<longrightarrow> \<not> necessary a)"
    and constraint: "(\<forall> a. forced a \<longrightarrow> necessary a)"
  shows "(\<forall> a. willed a \<longrightarrow> \<not> forced a)"
using assms by blast

lemma a_direct_production_rule_would_exclude_every_omission_without_positive_willing:
  fixes a :: "'act"
    and voluntary fromWill positive :: "'act \<Rightarrow> bool"
  assumes definitionV: "(\<forall> x. voluntary x \<longrightarrow> fromWill x)"
    and onlyDirect: "(\<forall> x. fromWill x \<longrightarrow> positive x)"
    and idle: "\<not> positive a"
  shows "\<not> voluntary a"
using assms by blast

lemma the_objection_from_sin_needs_objective_disorder_to_imply_opposition_to_the_will:
  fixes sinful :: "'act"
    and againstRational againstInclination forced :: "'act \<Rightarrow> bool"
  assumes disordered: "againstRational sinful"
    and transfer: "(\<forall> a. againstRational a \<longrightarrow> againstInclination a)"
    and violence: "(\<forall> a. againstInclination a \<longrightarrow> forced a)"
  shows "forced sinful"
using assms by blast

end
