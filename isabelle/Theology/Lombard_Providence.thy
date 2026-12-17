theory Lombard_Providence
  imports Lombard_Relations_And_Knowledge
begin

lemma presence_exceeds_gracious_indwelling:
  fixes unsanctified :: "'creature"
    and present indwells graced :: "'creature \<Rightarrow> bool"
  assumes everywhere: "\<forall>c. present c"
    and gracious: "\<forall>c. indwells c \<longrightarrow> graced c"
    and ungraced: "\<not> graced unsanctified"
  shows "\<exists>c. present c \<and> \<not> indwells c"
  using assms by metis

lemma universal_presence_excludes_local_limitation:
  fixes present :: "'place \<Rightarrow> bool"
    and bounded :: "bool"
  assumes everywhere: "\<forall>p. present p"
    and circumscription: "bounded \<longrightarrow> (\<exists>p. \<not> present p)"
  shows "\<not> bounded"
  using assms by metis

lemma foreknowledge_is_infallible_in_each_circumstance:
  fixes actual :: "'circumstance"
    and foreknown occurs :: "'circumstance \<Rightarrow> bool"
  assumes factive: "\<forall>w. foreknown w \<longrightarrow> occurs w"
    and actualKnowledge: "foreknown actual"
    and contingency: "\<exists>w. \<not> occurs w"
  shows "occurs actual \<and> (\<exists>w. \<not> occurs w \<and> \<not> foreknown w)"
  using assms by metis

lemma counterfactual_knowledge_is_not_acquisition_in_time:
  fixes actual other :: "'history"
    and occurs :: "'history \<Rightarrow> bool"
    and known :: "'history \<Rightarrow> 'time \<Rightarrow> bool"
  assumes absent: "\<not> occurs actual"
    and alternative: "occurs other"
    and eternalKnowledge: "\<forall>h. occurs h \<longrightarrow> (\<forall>t. known h t)"
  shows "actual \<noteq> other \<and> \<not> (\<exists>t. \<not> known other t)"
  using assms by metis

lemma election_excludes_joint_loss:
  fixes elect saved lost :: "'order \<Rightarrow> 'person \<Rightarrow> bool"
  assumes effect: "\<forall>w p. elect w p \<longrightarrow> saved w p"
    and ends: "\<forall>w p. saved w p \<longrightarrow> \<not> lost w p"
  shows "\<not> (\<exists>w p. elect w p \<and> lost w p)"
  using assms by metis

lemma foreseen_fault_and_prepared_punishment_are_distinct:
  fixes fault penalty :: "'object"
    and foreseen prepared :: "'object \<Rightarrow> bool"
  assumes foreknowledge: "foreseen fault"
    and noAuthor: "\<not> prepared fault"
    and justice: "prepared penalty"
  shows "fault \<noteq> penalty \<and> (\<exists>x. foreseen x \<and> \<not> prepared x)"
  using assms by metis

lemma received_faith_cannot_be_anterior_merit_of_election:
  fixes faith election :: "'ground"
    and prior :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes gift: "prior election faith"
    and transitive: "\<forall>x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    and irreflexive: "\<forall>x. \<not> prior x x"
  shows "\<not> prior faith election"
  using assms by metis

lemma past_event_remains_known_without_future_tense:
  fixes later :: "'time"
    and known future foreknown :: "'time \<Rightarrow> bool"
  assumes knowledge: "\<forall>t. known t"
    and past: "\<not> future later"
    and tense: "\<forall>t. foreknown t \<longrightarrow> future t"
  shows "known later \<and> \<not> foreknown later"
  using assms by metis

lemma incorruptibility_is_compatible_with_active_omnipotence:
  fixes wills canDo :: "'work \<Rightarrow> bool"
    and corruptible suffersDefect :: "bool"
  assumes efficacy: "\<forall>a. wills a \<longrightarrow> canDo a"
    and passivity: "corruptible \<longrightarrow> suffersDefect"
    and perfection: "\<not> suffersDefect"
  shows "(\<forall>a. wills a \<longrightarrow> canDo a) \<and> \<not> corruptible"
  using assms by metis

lemma possible_restoration_of_judas_exceeds_actual_works:
  fixes restoreJudas :: "'work"
    and canDo performed :: "'work \<Rightarrow> bool"
  assumes possibleRestoration: "canDo restoreJudas"
    and unexercised: "\<not> performed restoreJudas"
  shows "(\<exists>w. canDo w \<and> \<not> performed w) \<and> \<not> (\<forall>w. canDo w \<longrightarrow> performed w)"
  using assms by metis

lemma better_effect_does_not_require_a_better_manner:
  fixes actual better :: "'work"
    and superior :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
    and manner :: "'work \<Rightarrow> 'manner"
    and perfect :: "'manner"
  assumes improvement: "superior better actual"
    and strict: "\<forall>w. \<not> superior w w"
    and mannerOfAct: "\<forall>w. manner w = perfect"
  shows "better \<noteq> actual \<and> manner better = manner actual"
  using assms by metis

lemma one_power_under_changed_tenses:
  fixes future past :: "'description"
    and eventOf :: "'description \<Rightarrow> 'event"
    and powerOf :: "'event \<Rightarrow> 'power"
    and resurrection :: "'event"
  assumes anticipated: "eventOf future = resurrection"
    and accomplished: "eventOf past = resurrection"
  shows "powerOf (eventOf future) = powerOf (eventOf past)"
  using assms by metis

lemma command_to_abraham_is_not_a_decree_of_completion:
  fixes immolation :: "'action"
    and commands decrees occurs :: "'action \<Rightarrow> bool"
  assumes test: "commands immolation"
    and spared: "\<not> occurs immolation"
    and efficacy: "\<forall>a. decrees a \<longrightarrow> occurs a"
  shows "(\<exists>a. commands a \<and> \<not> decrees a) \<and> \<not> (\<forall>a. commands a \<longrightarrow> decrees a)"
  using assms by metis

lemma permission_excludes_authorship_and_effective_prevention:
  fixes evil :: "'action"
    and occurs wills prevents authors :: "'action \<Rightarrow> bool"
  assumes actual: "occurs evil"
    and notAuthor: "\<not> authors evil"
    and positiveWill: "\<forall>a. wills a \<longrightarrow> authors a"
    and prevention: "\<forall>a. prevents a \<longrightarrow> \<not> occurs a"
  shows "\<not> wills evil \<and> \<not> prevents evil"
  using assms by metis

lemma reward_or_judgment_fulfils_the_order:
  fixes obeys rewarded judged orderFulfilled :: "'agent \<Rightarrow> bool"
  assumes obedience: "\<forall>p. obeys p \<longrightarrow> rewarded p"
    and disobedience: "\<forall>p. \<not> obeys p \<longrightarrow> judged p"
    and rewardOrder: "\<forall>p. rewarded p \<longrightarrow> orderFulfilled p"
    and justiceOrder: "\<forall>p. judged p \<longrightarrow> orderFulfilled p"
  shows "\<forall>p. orderFulfilled p"
  using assms by metis

lemma agreement_on_outcome_does_not_measure_good_will:
  fixes dutiful impious :: "'agent"
    and outcome :: "'agent \<Rightarrow> 'outcome"
    and ordained :: "'outcome"
    and good :: "'agent \<Rightarrow> bool"
  assumes pious: "good dutiful"
    and spares: "outcome dutiful \<noteq> ordained"
    and corrupt: "\<not> good impious"
    and agrees: "outcome impious = ordained"
  shows "(\<not> (\<forall>p. outcome p = ordained \<longrightarrow> good p)) \<and> \<not> (\<forall>p. good p \<longrightarrow> outcome p = ordained)"
  using assms by metis

end
