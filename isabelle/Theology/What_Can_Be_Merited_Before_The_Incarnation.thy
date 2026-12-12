theory What_Can_Be_Merited_Before_The_Incarnation
  imports Personal_Union
begin

lemma an_answer_fitting_to_the_prayer_of_the_fathers_can_exceed_what_their_acts_strictly_earn:
  fixes union :: "'good"
    and fitting strictlyEarned withinReward :: "'good \<Rightarrow> bool"
  assumes prayer: "fitting union"
    and properReward: "(\<forall> g. strictlyEarned g \<longrightarrow> withinReward g)"
    and exceeds: "\<not> withinReward union"
  shows "fitting union \<and> \<not> strictlyEarned union \<and> \<not> ((\<forall> g. fitting g \<longrightarrow> strictlyEarned g))"
using assms by blast

lemma necessary_for_the_reward_does_not_mean_that_the_condition_is_earned_by_earning_the_reward:
  fixes act :: "'act"
    and life grace :: "'good"
    and earns :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
    and neededFor :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
    and priorToAct :: "'good \<Rightarrow> 'act \<Rightarrow> bool"
  assumes reward: "earns act life"
    and needed: "neededFor grace life"
    and source: "priorToAct grace act"
    and order: "(\<forall> a g. earns a g \<longrightarrow> \<not> priorToAct g a)"
  shows "\<not> earns act grace \<and> \<not> ((\<forall> a g pre. earns a g \<longrightarrow> neededFor pre g \<longrightarrow> earns a pre))"
using assms by blast

lemma meriting_fitness_to_bear_the_lord_gives_no_rule_for_meriting_every_condition_of_motherhood:
  fixes fitness union :: "'good"
    and merited requiredForOffice sanctifying precedesHerWork :: "'good \<Rightarrow> bool"
  assumes preparation: "merited fitness \<and> sanctifying fitness"
    and condition: "requiredForOffice fitness \<and> requiredForOffice union"
    and sourceOfGrace: "precedesHerWork union"
    and meritOrder: "(\<forall> g. merited g \<longrightarrow> \<not> precedesHerWork g)"
  shows "(merited fitness \<and> fitness \<noteq> union) \<and> \<not> ((\<forall> g. requiredForOffice g \<longrightarrow> merited g))"
using assms by metis

lemma augustines_head_and_members_comparison_excludes_merit_preceding_generation:
  fixes headRecipient members :: "'recipient"
    and antecedentWork :: "'act \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes bridge: "((\<exists> a. antecedentWork a headRecipient)) \<longrightarrow> (\<exists> b. antecedentWork b members)"
    and titus: "(\<forall> a. \<not> antecedentWork a members)"
  shows "\<not> ((\<exists> a. antecedentWork a headRecipient))"
using assms by blast

lemma an_act_already_presupposing_the_son_as_subject_cannot_be_an_earlier_price_of_union:
  fixes time :: "'act \<Rightarrow> nat"
    and first :: "nat"
    and hisAct merits :: "'act \<Rightarrow> bool"
  assumes subject: "(\<forall> a. hisAct a \<longrightarrow> first \<le> time a)"
    and priority: "(\<forall> a. merits a \<longrightarrow> time a < first)"
  shows "\<not> ((\<exists> a. hisAct a \<and> merits a))"
proof -
  have no_prior: "\<forall>a. hisAct a \<longrightarrow> \<not> merits a"
    by (rule no_prior_personal_merit[where moment=time and union_at=first and christs_act=hisAct and merits_union=merits]; use assms in blast)
  then show ?thesis by blast
qed

lemma the_grounds_of_grace_and_meriting_cannot_reverse_their_explanatory_order:
  fixes union grace work :: "'ground"
    and prior strictGround :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes transitive: "(\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z)"
    and strict: "(\<forall> x. \<not> prior x x)"
    and gift: "prior union grace"
    and principle: "prior grace work"
    and due: "(\<forall> x y. strictGround x y \<longrightarrow> prior x y)"
  shows "\<not> strictGround work union"
proof -
  have no_reverse: "\<not> prior work union"
    by (rule merit_cannot_ground_the_principle_of_grace[where union=union and grace=grace and merit=work and prior=prior]; use assms in blast)
  then show ?thesis using due by blast
qed

lemma a_good_of_one_private_person_cannot_strictly_ground_the_restoration_of_the_whole_nature:
  fixes work union :: "'good"
    and privateGood restoresAll :: "'good \<Rightarrow> bool"
    and strictCause adequate :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes limited: "privateGood work"
    and restoration: "restoresAll union"
    and cause: "(\<forall> x y. strictCause x y \<longrightarrow> adequate x y)"
    and proportion: "(\<forall> x y. privateGood x \<longrightarrow> restoresAll y \<longrightarrow> \<not> adequate x y)"
  shows "\<not> strictCause work union"
using assms by blast

end
