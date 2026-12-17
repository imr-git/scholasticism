theory The_Fear_One_Can_Anticipate
  imports Moral_Fear_Objects
begin

datatype object_of_alarm = Anticipation | Alarm | Danger
definition shrinks_from :: "object_of_alarm \<Rightarrow> object_of_alarm \<Rightarrow> bool" where
  "shrinks_from a b \<longleftrightarrow> (a = Anticipation \<and> b = Alarm) \<or> (a = Alarm \<and> b = Danger)"

lemma fearing_a_fear_can_give_two_different_objects_without_any_act_fleeing_itself:
  shows "shrinks_from Anticipation Alarm \<and> shrinks_from Alarm Danger \<and> (\<forall>x. \<not> shrinks_from x x) \<and> \<not> shrinks_from Anticipation Danger"
  unfolding shrinks_from_def by auto

lemma care_prompted_by_one_fear_can_prevent_another_while_leaving_the_first_fear_real:
  shows "\<exists>(anticipates :: bool \<Rightarrow> bool) (takesCare :: bool \<Rightarrow> bool) (laterAlarm :: bool \<Rightarrow> bool).
   (\<forall>h. anticipates h) \<and> (\<forall>h. takesCare h \<longrightarrow> \<not> laterAlarm h) \<and> (takesCare True \<and> \<not> laterAlarm True) \<and> (\<not> takesCare False \<and> laterAlarm False)"
  by (rule exI[of _ "\<lambda>h. True"], rule exI[of _ "\<lambda>h. h"], rule exI[of _ "\<lambda>h. \<not> h"], auto)

lemma the_present_act_can_anticipate_an_episode_that_has_yet_to_begin:
  fixes begins :: "'f \<Rightarrow> nat" and anticipates :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "anticipates first later" "begins first < begins later"
  shows "anticipates first later \<and> first \<noteq> later \<and> \<not> begins later \<le> begins first \<and> \<not> (\<forall>x y. anticipates x y \<longrightarrow> begins y \<le> begins x)"
proof -
  have distinct: "first \<noteq> later" using assms by auto
  have after: "\<not> begins later \<le> begins first" using assms by simp
  show ?thesis using distinct after assms by blast
qed

lemma voluntary_government_can_exclude_one_description_without_excluding_an_externally_imposed_fear:
  fixes underWill uncontrolled requiresResistance feared :: "'e \<Rightarrow> bool"
  assumes choice_: "underWill resolved" and selfrule: "\<forall>e. underWill e \<longrightarrow> \<not> feared e"
    and danger: "uncontrolled impending" and necessity: "\<forall>e. uncontrolled e \<longrightarrow> requiresResistance e"
    and appraisal: "\<forall>e. requiresResistance e \<longrightarrow> feared e"
  shows "(underWill resolved \<and> \<not> feared resolved) \<and> (\<exists>e. uncontrolled e \<and> feared e \<and> e \<noteq> resolved) \<and> \<not> (\<forall>e. \<not> feared e)"
  using fear_can_itself_be_feared_under_exterior_aspect[where uncontrolledImminent=uncontrolled and requiresResistance=requiresResistance and feared=feared, OF danger necessity appraisal] choice_ selfrule by blast

datatype recursive_passion = LoveAct | GriefAct | FearAct

lemma the_examples_of_love_and_grief_leave_the_analogy_to_fear_in_need_of_a_premise:
  shows "\<exists>accepts rejects :: recursive_passion \<Rightarrow> bool.
    (accepts LoveAct \<and> accepts GriefAct \<and> accepts FearAct) \<and> (rejects LoveAct \<and> rejects GriefAct \<and> \<not> rejects FearAct)"
  by (rule exI[of _ "\<lambda>p. True"], rule exI[of _ "\<lambda>p. p \<noteq> FearAct"], auto)

end
