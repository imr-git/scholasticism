theory Willing_Attention_And_Assent_Under_Command
  imports Moral_Command Moral_Movers
begin

lemma a_divided_self_directive_can_fail_while_a_complete_directive_to_will_is_fulfilled:
  fixes divided settled :: "'occasion"
    and directs complete wills :: "'occasion \<Rightarrow> bool"
  assumes conflict: "directs divided \<and> \<not> wills divided"
    and settledCase: "directs settled \<and> complete settled"
    and whole: "(\<forall> t. directs t \<longrightarrow> complete t \<longrightarrow> wills t)"
  shows "\<not> complete divided \<and> wills settled \<and> \<not> ((\<forall> t. directs t \<longrightarrow> wills t))"
using assms by blast

lemma one_agent_can_understand_a_directive_and_will_under_it_through_distinct_powers:
  fixes mind will :: "'power"
    and person :: "'person"
    and owner :: "'power \<Rightarrow> 'person"
    and understands desires :: "'power \<Rightarrow> bool"
  assumes intellect: "understands mind"
    and appetite: "desires will \<and> \<not> understands will"
    and unity: "owner mind = person \<and> owner will = person"
  shows "(owner mind = owner will \<and> mind \<noteq> will) \<and> ((\<exists> p. owner p = person \<and> understands p)) \<and> ((\<exists> p. owner p = person \<and> desires p))"
using assms by metis

lemma a_first_willing_can_be_uncommanded_while_a_later_willing_falls_under_a_directive:
  fixes first later :: "'act"
    and wills judged ordered commandable :: "'act \<Rightarrow> bool"
  assumes initial: "wills first \<and> \<not> commandable first"
    and voluntary: "wills later"
    and good: "judged later"
    and order: "(\<forall> x. wills x \<longrightarrow> judged x \<longrightarrow> ordered x)"
    and scope: "(\<forall> x. ordered x \<longrightarrow> commandable x)"
  shows "((\<exists> x. wills x \<and> commandable x)) \<and> \<not> ((\<forall> x. wills x \<longrightarrow> commandable x))"
proof -
  have someAct: "\<exists>x. wills x \<and> commandable x"
    by (rule an_act_of_willing_can_be_commanded[where willing=wills and judgedGood=judged and ordered=ordered and commandable=commandable and a=later, OF voluntary good order scope])
  show ?thesis by (rule conjI[OF someAct]) (use initial in blast)
qed

lemma the_first_volition_cannot_require_a_prior_directive_of_the_same_deliberating_agent:
  fixes first :: "'act"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and selfMoved otherMoved byDirective :: "'act \<Rightarrow> bool"
  assumes origin: "(\<forall> x. \<not> prior x first)"
    and mediated: "(\<forall> x. selfMoved x \<longrightarrow> (\<exists> y. prior y x))"
    and source: "selfMoved first \<or> otherMoved first"
    and order: "(\<forall> x. byDirective x \<longrightarrow> (\<exists> y. prior y x))"
  shows "otherMoved first \<and> \<not> byDirective first"
proof -
  have moved: "otherMoved first"
    by (rule first_volition_needs_an_exterior_mover[where prior=prior and firstAct=first and selfMoved=selfMoved and externallyMoved=otherMoved, OF origin mediated source])
  show ?thesis by (rule conjI[OF moved]) (use origin order in blast)
qed

lemma one_reason_can_order_another_of_its_acts_without_making_an_act_prior_to_itself:
  fixes directive inquiry :: "'act"
    and power :: "'act \<Rightarrow> 'power"
    and orders :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes selfDirection: "orders directive inquiry"
    and oneFaculty: "power directive = power inquiry"
    and noCycle: "(\<forall> a. \<not> orders a a)"
  shows "directive \<noteq> inquiry \<and> \<not> ((\<forall> x y. orders x y \<longrightarrow> power x \<noteq> power y))"
using assms by metis

lemma a_conclusion_can_receive_its_force_from_principles_known_by_the_same_intellect:
  fixes principle conclusion :: "'object"
    and knower :: "'object \<Rightarrow> 'person"
    and depends :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes reason: "knower principle = knower conclusion"
    and inference: "depends conclusion principle"
    and strict: "(\<forall> x. \<not> depends x x)"
  shows "principle \<noteq> conclusion \<and> \<not> ((\<forall> x y. depends x y \<longrightarrow> knower x \<noteq> knower y))"
using assms by metis

lemma being_able_to_attend_is_compatible_with_being_unable_to_suspend_assent_to_a_first_principle:
  fixes attention principle doubtful :: "'act"
    and directs maySuspend necessary :: "'act \<Rightarrow> bool"
  assumes exercise: "directs attention"
    and immediate: "necessary principle"
    and necessity: "(\<forall> a. necessary a \<longrightarrow> \<not> maySuspend a)"
    and openCase: "maySuspend doubtful"
  shows "(directs attention \<and> \<not> maySuspend principle) \<and> (maySuspend doubtful \<and> principle \<noteq> doubtful)"
proof -
  have limit: "directs attention \<and> \<not> maySuspend principle"
    by (rule attention_and_necessary_assent[where directs=directs and maySuspend=maySuspend and necessaryAssent=necessary and attention=attention and assent=principle, OF exercise immediate necessity])
  then show ?thesis using openCase by metis
qed

lemma a_direction_to_search_can_be_obeyed_without_the_truth_yet_being_apprehended:
  fixes caseAtHand :: "'inquiry"
    and attends hasLight grasps :: "'inquiry \<Rightarrow> bool"
  assumes search: "attends caseAtHand"
    and needed: "(\<forall> x. grasps x \<longrightarrow> hasLight x)"
    and lack: "\<not> hasLight caseAtHand"
  shows "\<not> grasps caseAtHand \<and> \<not> ((\<forall> x. attends x \<longrightarrow> grasps x))"
using assms by blast

end
