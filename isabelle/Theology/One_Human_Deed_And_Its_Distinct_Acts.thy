theory One_Human_Deed_And_Its_Distinct_Acts
  imports Moral_Command
begin

lemma deliberative_use_precedes_command_while_executive_use_can_fall_to_another_agent:
  fixes deliberate selection direct execute :: "'act"
    and issuer hearer :: "'person"
    and agent :: "'act \<Rightarrow> 'person"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes counsel: "prior deliberate selection"
    and decision: "prior selection direct"
    and effect: "prior direct execute"
    and strict: "(\<forall> x y. prior x y \<longrightarrow> \<not> prior y x)"
    and transitive: "(\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z)"
    and personal: "agent direct = issuer \<and> agent execute = hearer"
    and interpersonal: "issuer \<noteq> hearer"
  shows "(prior deliberate direct \<and> prior direct execute \<and> deliberate \<noteq> execute) \<and> agent direct \<noteq> agent execute"
proof -
  have later: "prior selection execute" using decision effect transitive by blast
  from executive_use_follows_choice[where precedes=prior and considering=deliberate and choice=selection and acting=execute, OF counsel later strict]
  have diff: "deliberate \<noteq> execute" by blast
  then show ?thesis using assms by metis
qed

lemma distinguishing_the_directive_power_from_the_executor_does_not_split_the_complete_human_deed:
  fixes order performance :: "'part"
    and deed :: "'whole"
    and belongs :: "'part \<Rightarrow> 'whole"
    and formal material :: "'part \<Rightarrow> bool"
  assumes directive: "formal order"
    and acted: "material performance"
    and roles: "(\<forall> p. formal p \<longrightarrow> \<not> material p)"
    and form: "belongs order = deed"
    and matter: "belongs performance = deed"
  shows "(belongs order = belongs performance \<and> order \<noteq> performance) \<and> \<not> ((\<forall> p q. belongs p = belongs q \<longrightarrow> p = q))"
proof -
  have whole: "belongs order = belongs performance \<and> order \<noteq> performance"
    by (rule command_and_execution_one_human_deed[where belongs=belongs and formal=formal and material=material and command=order and execution=performance and deed=deed, OF directive acted roles form matter])
  then show ?thesis by blast
qed

lemma a_command_can_be_issued_without_execution_although_both_belong_to_one_completed_deed:
  fixes failed completed :: "'occasion"
    and issues executes oneWhole :: "'occasion \<Rightarrow> bool"
  assumes failure: "issues failed \<and> \<not> executes failed"
    and performance: "issues completed \<and> executes completed"
    and directed: "(\<forall> occasion. issues occasion \<longrightarrow> executes occasion \<longrightarrow> oneWhole occasion)"
  shows "(failed \<noteq> completed \<and> oneWhole completed) \<and> \<not> ((\<forall> occasion. issues occasion \<longrightarrow> executes occasion))"
using assms by metis

lemma priority_within_an_ordered_whole_need_not_be_priority_between_two_wholes:
  fixes director executor :: "'part"
    and wholeOf :: "'part \<Rightarrow> 'whole"
    and prior :: "'part \<Rightarrow> 'part \<Rightarrow> bool"
  assumes earlier: "prior director executor"
    and directed: "wholeOf director = wholeOf executor"
    and strict: "(\<forall> x. \<not> prior x x)"
  shows "(director \<noteq> executor \<and> wholeOf director = wholeOf executor) \<and> \<not> ((\<forall> p q. prior p q \<longrightarrow> wholeOf p \<noteq> wholeOf q))"
using assms by metis

lemma one_species_or_one_collection_can_include_numerically_distinct_beings:
  fixes a b :: "'member"
    and groupOf :: "'member \<Rightarrow> 'group"
    and speciesOf :: "'member \<Rightarrow> 'species"
  assumes two: "a \<noteq> b"
    and gathered: "groupOf a = groupOf b"
    and kind: "speciesOf a = speciesOf b"
  shows "\<not> ((\<forall> x y. groupOf x = groupOf y \<longrightarrow> x = y)) \<and> \<not> ((\<forall> x y. speciesOf x = speciesOf y \<longrightarrow> x = y))"
using assms by blast

end
