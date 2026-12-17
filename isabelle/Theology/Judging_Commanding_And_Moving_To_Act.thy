theory Judging_Commanding_And_Moving_To_Act
  imports Moral_Command
begin

lemma the_motive_force_of_a_rational_command_can_come_from_the_will:
  fixes directive impulse :: "'act"
    and command orders moves rational priorWill :: "'act \<Rightarrow> bool"
  assumes character: "(\<forall> x. command x \<longrightarrow> orders x \<and> moves x)"
    and reason: "(\<forall> x. orders x \<longrightarrow> rational x)"
    and exercise: "(\<forall> x. moves x \<longrightarrow> priorWill x)"
    and actual: "command directive"
    and mere: "moves impulse \<and> \<not> orders impulse"
  shows "(rational directive \<and> priorWill directive) \<and> \<not> ((\<forall> x. moves x \<longrightarrow> command x))"
proof -
  have nature: "rational directive \<and> priorWill directive"
    by (rule command_as_rational_motion[where command=command and orders=orders and moves=moves and rational=rational and presupposesWill=priorWill, OF character reason exercise actual])
  show ?thesis by (rule conjI[OF nature]) (use character mere in blast)
qed

lemma the_power_that_bears_free_choice_and_the_cause_of_its_openness_can_differ:
  fixes will reason :: "'power"
    and first second :: "'good"
    and conceives openTo :: "'power \<Rightarrow> 'good \<Rightarrow> bool"
  assumes subject: "will \<noteq> reason"
    and variety: "first \<noteq> second \<and> conceives reason first \<and> conceives reason second"
    and ground: "(\<forall> g. conceives reason g \<longrightarrow> openTo will g)"
  shows "(openTo will first \<and> openTo will second \<and> first \<noteq> second) \<and> \<not> ((\<forall> p q g. conceives p g \<longrightarrow> openTo q g \<longrightarrow> q = p))"
using assms by metis

lemma the_same_deed_may_be_announced_as_to_be_done_without_yet_being_commanded:
  fixes report order :: "'speech"
    and announces :: "'speech \<Rightarrow> 'work"
    and mobilizes reasonAct command :: "'speech \<Rightarrow> bool"
  assumes content: "announces report = announces order"
    and reason: "reasonAct report \<and> reasonAct order"
    and motion: "\<not> mobilizes report \<and> mobilizes order"
    and imperative: "(\<forall> s. command s \<longleftrightarrow> reasonAct s \<and> mobilizes s)"
  shows "(command order \<and> \<not> command report) \<and> \<not> ((\<forall> s t. announces s = announces t \<longrightarrow> (command s \<longleftrightarrow> command t)))"
using assms by metis

lemma the_power_to_which_appetite_hearkens_has_the_directing_role:
  fixes appetite reason :: "'power"
    and obeys directs :: "'power \<Rightarrow> 'power \<Rightarrow> bool"
    and appetitive :: "'power \<Rightarrow> bool"
  assumes witness: "obeys appetite reason"
    and order: "(\<forall> p q. obeys p q \<longrightarrow> directs q p)"
    and will: "appetitive appetite"
    and faculty: "\<not> appetitive reason"
  shows "directs reason appetite \<and> appetite \<noteq> reason"
using assms by metis

lemma a_body_moved_by_appetite_can_be_obedient_in_a_wide_sense_without_a_rational_command:
  fixes animal :: "'agent"
    and beast movesBodily commands orders rational :: "'agent \<Rightarrow> bool"
  assumes brute: "beast animal"
    and capacity: "movesBodily animal"
    and limit: "(\<forall> a. beast a \<longrightarrow> \<not> rational a)"
    and ordering: "(\<forall> a. commands a \<longrightarrow> orders a)"
    and intellect: "(\<forall> a. orders a \<longrightarrow> rational a)"
  shows "(movesBodily animal \<and> \<not> commands animal) \<and> \<not> ((\<forall> a. movesBodily a \<longrightarrow> commands a))"
proof -
  have n: "\<not> commands animal"
    by (rule a_brute_cannot_command[where beast=beast and commands=commands and orders=orders and rational=rational, OF brute limit ordering intellect])
  show ?thesis using n capacity by blast
qed

lemma impulse_to_action_can_follow_natural_instinct_or_a_rational_order:
  fixes animal person :: "'agent"
    and impulse natural selfOrders commands :: "'agent \<Rightarrow> bool"
  assumes instinct: "natural animal \<and> impulse animal \<and> \<not> selfOrders animal"
    and human: "impulse person \<and> selfOrders person \<and> commands person"
    and proper: "(\<forall> a. commands a \<longrightarrow> selfOrders a)"
  shows "(impulse animal \<and> \<not> commands animal \<and> commands person) \<and> \<not> ((\<forall> a. impulse a \<longrightarrow> selfOrders a))"
using assms by blast

lemma the_command_can_follow_one_act_of_will_and_precede_the_will_using_the_instrument:
  fixes choice command operating useAct :: "'act"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes decision: "prior choice command"
    and order: "prior command operating"
    and same: "operating = useAct"
    and strict: "(\<forall> x. \<not> prior x x)"
    and transitive: "(\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z)"
  shows "(prior choice command \<and> prior command useAct \<and> command \<noteq> useAct) \<and> \<not> prior useAct command"
proof -
  have e: "prior command useAct \<and> command \<noteq> useAct"
    by (rule command_precedes_executive_use[where before=prior and command=command and operation=operating and useAct=useAct, OF order same strict])
  then show ?thesis using decision strict transitive by metis
qed

lemma being_a_means_can_make_the_command_an_object_prior_to_the_act_of_using_it:
  fixes command useAct :: "'stage"
    and objectOf before :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes means: "objectOf command useAct"
    and objective: "(\<forall> x y. objectOf x y \<longrightarrow> before x y)"
    and asymmetry: "(\<forall> x y. before x y \<longrightarrow> \<not> before y x)"
  shows "before command useAct \<and> \<not> before useAct command"
using assms by blast

lemma ordering_a_use_of_reason_and_using_reason_to_issue_a_command_can_both_have_priority:
  fixes firstCommand useReason nextCommand :: "'act"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes directive: "prior firstCommand useReason"
    and application: "prior useReason nextCommand"
    and transitive: "(\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z)"
    and strict: "(\<forall> x. \<not> prior x x)"
  shows "firstCommand \<noteq> nextCommand \<and> \<not> prior nextCommand firstCommand"
using assms by metis

end
