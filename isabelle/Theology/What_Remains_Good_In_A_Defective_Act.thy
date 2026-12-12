theory What_Remains_Good_In_A_Defective_Act
  imports Being_And_Goodness Moral_Goodness
begin

lemma excluding_defective_actions_from_good_causal_power_requires_a_further_premise:
  fixes acts possessesGoodPower evilAct :: "'deed \<Rightarrow> bool"
  assumes dionysius: "(\<forall> a. acts a \<longrightarrow> possessesGoodPower a)"
    and prohibition: "(\<forall> a. possessesGoodPower a \<longrightarrow> \<not> evilAct a)"
  shows "(\<forall> a. acts a \<longrightarrow> \<not> evilAct a)"
using assms by blast

lemma a_living_subject_and_a_real_deed_can_each_lack_a_perfection_due_in_its_own_order:
  fixes person :: "'subject"
    and a :: "'deed"
    and sight :: "'power"
    and measure :: "'circumstance"
    and alive existsSimply goodAsLiving completeLife :: "'subject \<Rightarrow> bool"
    and duePower hasPower :: "'subject \<Rightarrow> 'power \<Rightarrow> bool"
    and actual goodAsAct goodAct :: "'deed \<Rightarrow> bool"
    and dueCirc observed :: "'deed \<Rightarrow> 'circumstance \<Rightarrow> bool"
  assumes life: "alive person"
    and being: "(\<forall> x. alive x \<longrightarrow> existsSimply x)"
    and vitalGood: "(\<forall> x. alive x \<longrightarrow> goodAsLiving x)"
    and personWhole: "(\<forall> x. completeLife x \<longrightarrow> (\<forall> f. duePower x f \<longrightarrow> hasPower x f))"
    and blind: "duePower person sight \<and> \<not> hasPower person sight"
    and actGood: "(\<forall> x. actual x \<longrightarrow> goodAsAct x)"
    and actWhole: "(\<forall> x f. goodAct x \<longrightarrow> dueCirc x f \<longrightarrow> observed x f)"
    and performance: "actual a"
    and owed: "dueCirc a measure"
    and lack: "\<not> observed a measure"
  shows "(existsSimply person \<and> goodAsLiving person \<and> \<not> completeLife person) \<and> (goodAsAct a \<and> \<not> goodAct a)"
proof -
  have h: "existsSimply person \<and> goodAsLiving person \<and> \<not> completeLife person"
    by (rule a_substance_can_exist_without_qualification_while_still_awaiting_its_final_good[where x=person and substantial=alive and due=duePower and has=hasPower])
       (use life being vitalGood personWhole blind in blast)+
  have d: "goodAsAct a \<and> \<not> goodAct a"
    by (rule privation_and_goodness_in_a_respect[where actual=actual and due=dueCirc and has=observed and feature=measure, OF actGood actWhole performance owed lack])
  show ?thesis using h d by blast
qed

lemma a_defective_cause_needs_some_good_to_act_and_may_fail_a_due_condition:
  fixes act :: "'deed"
    and operates existsInAct goodInSomeRespect hasDefect goodWithoutQualification :: "'deed \<Rightarrow> bool"
  assumes real: "operates act"
    and operationPresupposesBeing: "(\<forall> a. operates a \<longrightarrow> existsInAct a)"
    and beingIsGood: "(\<forall> a. existsInAct a \<longrightarrow> goodInSomeRespect a)"
    and fault: "hasDefect act"
    and integrity: "(\<forall> a. goodWithoutQualification a \<longrightarrow> \<not> hasDefect a)"
  shows "goodInSomeRespect act \<and> \<not> goodWithoutQualification act \<and> \<not> ((\<forall> a. goodInSomeRespect a \<longrightarrow> goodWithoutQualification a))"
using assms by blast

lemma having_the_power_to_walk_does_not_imply_having_every_power_that_directs_walking:
  fixes walker :: "'agent"
    and locomotion vision :: "'power"
    and has directs :: "'agent \<Rightarrow> 'power \<Rightarrow> bool"
    and walks :: "'agent \<Rightarrow> bool"
  assumes motor: "has walker locomotion"
    and act: "walks walker"
    and guide: "directs walker vision"
    and blind: "\<not> has walker vision"
  shows "locomotion \<noteq> vision \<and> ((\<exists> x. walks x \<and> ((\<exists> f. has x f)) \<and> ((\<exists> f. directs x f \<and> \<not> has x f))))"
using assms by blast

lemma an_act_can_cause_generation_in_one_respect_while_its_moral_disorder_does_not_generate:
  fixes union :: "'deed"
    and generative disorder :: "'aspect"
    and child :: "'effect"
    and directEffectBy :: "'deed \<Rightarrow> 'aspect \<Rightarrow> 'effect \<Rightarrow> bool"
    and morallyDefective :: "'deed \<Rightarrow> bool"
  assumes physical: "directEffectBy union generative child"
    and rational: "morallyDefective union"
    and privation: "\<not> directEffectBy union disorder child"
  shows "generative \<noteq> disorder \<and> \<not> ((\<forall> a. morallyDefective a \<longrightarrow> \<not> ((\<exists> r e. directEffectBy a r e))))"
using assms by blast

lemma the_deeds_reported_in_john_supply_an_instance_for_the_saying_about_light:
  fixes does :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
    and evil :: "'deed \<Rightarrow> bool"
    and hatesLight :: "'person \<Rightarrow> bool"
  assumes precedingVerse: "(\<exists> p a. does p a \<and> evil a)"
    and saying: "(\<forall> p a. does p a \<longrightarrow> evil a \<longrightarrow> hatesLight p)"
  shows "(\<exists> p a. does p a \<and> evil a \<and> hatesLight p)"
using assms by blast

lemma the_saying_about_light_alone_does_not_force_an_evil_deed:
  "\<exists>(evil::unit \<Rightarrow> bool) hatesLight. (\<forall>x. evil x \<longrightarrow> hatesLight x) \<and> \<not> (\<exists>x. evil x)"
  by (rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. False"]) simp

end
