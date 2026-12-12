theory What_Can_Be_Chosen
  imports Moral_Choice
begin

lemma selecting_an_instrument_or_possessing_money_involves_an_act_of_the_agent:
  fixes tool money :: "'thing"
    and usingTool holding :: "'act"
    and chosen :: "'thing \<Rightarrow> bool"
    and makes uses involves :: "'act \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes intervention: "(\<forall> g. chosen g \<longrightarrow> (\<exists> a. makes a g \<or> uses a g))"
    and production: "(\<forall> a g. makes a g \<longrightarrow> involves a g)"
    and application: "(\<forall> a g. uses a g \<longrightarrow> involves a g)"
    and selectTool: "chosen tool"
    and byUse: "uses usingTool tool"
    and possession: "uses holding money"
    and notMade: "\<not> makes holding money"
  shows "((\<exists> a. involves a tool)) \<and> involves usingTool tool \<and> involves holding money \<and> \<not> ((\<forall> a g. involves a g \<longrightarrow> makes a g))"
proof -
  have r: "\<exists> a. involves a tool" by (rule things_chosen_through_action[where chosen=chosen and makes=makes and uses=uses, OF intervention production application selectTool])
  with application byUse possession notMade show ?thesis by blast
qed

lemma assenting_to_an_opinion_is_an_internal_act_and_nominating_a_candidate_an_electors_act:
  fixes assent naming :: "'act"
    and opinion office :: "'object"
    and voter bystander :: "'person"
    and actOf :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and toward :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and external :: "'act \<Rightarrow> bool"
    and elects :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes assents: "actOf voter assent \<and> toward assent opinion \<and> \<not> external assent"
    and nominates: "actOf voter naming \<and> toward naming office"
    and requiredAct: "(\<forall> a obj. elects a obj \<longrightarrow> (\<exists> x. actOf a x \<and> toward x obj))"
    and bystands: "\<not> ((\<exists> x. actOf bystander x \<and> toward x office))"
  shows "((\<exists> x. actOf voter x \<and> toward x opinion \<and> \<not> external x)) \<and> ((\<exists> x. actOf voter x \<and> toward x office)) \<and> \<not> elects bystander office"
using assms by blast

lemma a_conditional_wish_and_an_erroneously_chosen_project_have_different_conditions:
  fixes wish project :: "'task"
    and wouldWant chosen effective appearsFeasible feasible :: "'task \<Rightarrow> bool"
  assumes route: "(\<forall> t. chosen t \<longrightarrow> effective t)"
    and judged: "(\<forall> t. effective t \<longrightarrow> appearsFeasible t)"
    and wishes: "wouldWant wish"
    and seenLimit: "\<not> appearsFeasible wish"
    and undertaken: "chosen project"
    and incapacity: "\<not> feasible wish \<and> \<not> feasible project"
  shows "(wouldWant wish \<and> \<not> chosen wish \<and> \<not> feasible wish) \<and> (chosen project \<and> appearsFeasible project \<and> \<not> feasible project) \<and> wish \<noteq> project"
proof -
  have no: "\<not> chosen wish" by (rule choice_requires_apparent_possibility[where appearsEffective=effective and appearsPossible=appearsFeasible, OF route judged seenLimit])
  with assms show ?thesis by metis
qed

lemma impossibility_of_one_indispensable_step_blocks_that_route_to_the_end:
  fixes byRoute makesStep achieves :: "'case \<Rightarrow> bool"
    and witness :: "'case"
  assumes indispensable: "(\<forall> w. byRoute w \<longrightarrow> makesStep w)"
    and impossible: "(\<forall> w. \<not> makesStep w)"
    and otherWay: "achieves witness"
  shows "(\<not> ((\<exists> w. byRoute w))) \<and> ((\<exists> w. achieves w \<and> \<not> byRoute w))"
using assms by blast

lemma deference_to_a_superior_can_reopen_an_attempt_without_ensuring_its_success:
  fixes first second :: "'case"
    and initial accepts attempts succeeds :: "'case \<Rightarrow> bool"
  assumes ownEstimate: "\<not> initial first \<and> \<not> initial second"
    and deference: "accepts first \<and> accepts second"
    and obedience: "(\<forall> w. accepts w \<longrightarrow> attempts w)"
    and outcomes: "succeeds first \<and> \<not> succeeds second"
  shows "(attempts first \<and> attempts second) \<and> \<not> ((\<forall> w. attempts w \<longrightarrow> initial w)) \<and> \<not> ((\<forall> w. attempts w \<longrightarrow> succeeds w))"
using assms by blast

lemma liberty_in_exercising_an_act_and_liberty_among_particular_goods_are_distinct:
  fixes rest left right :: "'case"
    and a b :: "'good"
    and picks :: "'case \<Rightarrow> 'good \<Rightarrow> bool"
    and willsHappiness :: "'case \<Rightarrow> bool"
  assumes always: "(\<forall> w. willsHappiness w)"
    and omission: "(\<forall> g. \<not> picks rest g)"
    and alternatives: "picks left a \<and> picks right b"
    and different: "a \<noteq> b"
    and single: "(\<forall> w x y. picks w x \<longrightarrow> picks w y \<longrightarrow> x = y)"
  shows "(willsHappiness rest \<and> \<not> ((\<exists> g. picks rest g))) \<and> (willsHappiness left \<and> picks left a \<and> \<not> picks left b) \<and> (willsHappiness right \<and> picks right b \<and> \<not> picks right a)"
using assms by metis

lemma a_means_open_to_refusal_can_be_appraised_as_a_good_under_another_aspect:
  fixes means particular defect mayRefuse necessary attractive :: "'good \<Rightarrow> bool"
    and candidate happiness :: "'good"
  assumes relative: "(\<forall> x. means x \<longrightarrow> particular x)"
    and limits: "(\<forall> x. particular x \<longrightarrow> defect x)"
    and avoid: "(\<forall> x. defect x \<longrightarrow> mayRefuse x)"
    and necessity: "(\<forall> x. necessary x \<longrightarrow> \<not> mayRefuse x)"
    and proposed: "means candidate"
    and appeal: "attractive candidate"
    and perfect: "\<not> defect happiness"
  shows "(attractive candidate \<and> mayRefuse candidate \<and> \<not> necessary candidate) \<and> \<not> means happiness"
proof -
  have no: "\<not> necessary candidate" by (rule particular_goods_leave_choice_open[where means=means and particular=particular and seenDeficient=defect and canRefuse=mayRefuse, OF relative limits avoid necessity proposed])
  with assms show ?thesis by blast
qed

lemma conditional_necessity_of_motion_while_running_allows_a_case_without_motion:
  fixes runner resting :: "'case"
    and runs moves reaches usesStep seesNeed :: "'case \<Rightarrow> bool"
  assumes implication: "(\<forall> w. runs w \<longrightarrow> moves w)"
    and exercise: "runs runner"
    and still: "\<not> moves resting"
    and withoutStep: "reaches resting \<and> \<not> usesStep resting"
    and unrecognized: "\<not> seesNeed runner"
  shows "(moves runner \<and> \<not> runs resting) \<and> \<not> ((\<forall> w. moves w)) \<and> \<not> ((\<forall> w. reaches w \<longrightarrow> usesStep w)) \<and> (runs runner \<and> \<not> seesNeed runner)"
using assms by blast

lemma equality_under_one_comparison_does_not_require_equality_under_every_consideration:
  fixes left right :: "'food"
    and distance firstMeasure :: "'food \<Rightarrow> nat"
    and furtherReason :: "'food \<Rightarrow> bool"
  assumes equalDistance: "distance left = distance right"
    and equalTaste: "firstMeasure left = firstMeasure right"
    and additional: "furtherReason left \<and> \<not> furtherReason right"
  shows "left \<noteq> right \<and> \<not> ((\<forall> x y. distance x = distance y \<longrightarrow> firstMeasure x = firstMeasure y \<longrightarrow> (furtherReason x \<longleftrightarrow> furtherReason y)))"
using assms by metis

end
