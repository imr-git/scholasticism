theory Faith_As_Virtue
  imports Faith_Confession
begin

lemma hebrews_identifies_two_features_of_faith:
  fixes beginsHope assentsUnseen firmlyGrounded evidenceOfUnseen :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "beginsHope a \<and> assentsUnseen a"
    "\<forall> x. beginsHope x \<longrightarrow> firmlyGrounded x"
    "\<forall> x. assentsUnseen x \<longrightarrow> evidenceOfUnseen x"
  shows "firmlyGrounded a \<and> evidenceOfUnseen a"
  using assms by blast

lemma the_immediate_subject_of_faith_is_the_intellect:
  fixes subjectOf immediatePower :: "'h \<Rightarrow> 'p"
    and faith :: "'h"
    and intellect :: "'p"
  assumes "immediatePower faith = intellect"
    "\<forall> h. subjectOf h = immediatePower h"
  shows "subjectOf faith = intellect"
  using assms by metis

lemma charity_forms_faith_through_the_end_of_willing:
  fixes fromCharity orderedToDivineEnd formed :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "fromCharity a"
    "\<forall> x. fromCharity x \<longrightarrow> orderedToDivineEnd x"
    "\<forall> x. orderedToDivineEnd x \<longrightarrow> formed x"
  shows "formed a"
  using assms by blast

lemma a_change_in_charity_need_not_replace_the_intellectual_habit:
  fixes intellectualHabit :: "'t \<Rightarrow> 'h"
    and charity :: "'t \<Rightarrow> bool"
    and earlier later :: "'t"
  assumes "intellectualHabit earlier = intellectualHabit later"
    "\<not> charity earlier \<and> charity later"
  shows "earlier \<noteq> later \<and> intellectualHabit earlier = intellectualHabit later"
  using assms by metis

lemma formed_faith_meets_the_conditions_for_a_good_human_act:
  fixes trueAssent rightWill perfectAct :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "trueAssent act"
    "rightWill act"
    "\<forall> x. trueAssent x \<longrightarrow> rightWill x \<longrightarrow> perfectAct x"
  shows "perfectAct act"
  using assms by blast

lemma unity_of_formal_ground_does_not_merge_distinct_bearers:
  fixes bearer :: "'h \<Rightarrow> 'p"
    and ground :: "'h \<Rightarrow> 'g"
    and a b :: "'h"
    and firstTruth :: "'g"
  assumes "bearer a \<noteq> bearer b"
    "ground a = firstTruth \<and> ground b = firstTruth"
  shows "a \<noteq> b \<and> ground a = ground b"
  using assms by metis

lemma removing_an_obstacle_and_giving_a_principle_are_distinct_kinds_of_priority:
  fixes removesObstacle presentsEnd preparatoryPriority intrinsicPriority :: "'h \<Rightarrow> bool"
    and courage faith :: "'h"
  assumes "removesObstacle courage"
    "presentsEnd faith"
    "\<forall> x. removesObstacle x \<longrightarrow> preparatoryPriority x"
    "\<forall> x. presentsEnd x \<longrightarrow> intrinsicPriority x"
  shows "preparatoryPriority courage \<and> intrinsicPriority faith"
  using assms by blast

lemma certainty_by_source_can_exceed_certainty_to_us:
  fixes surerSource moreEvident :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and faith science :: "'h"
  assumes "surerSource faith science"
    "moreEvident science faith"
    "\<forall> x y. moreEvident x y \<longrightarrow> \<not> moreEvident y x"
  shows "\<not> (\<forall> x y. surerSource x y \<longrightarrow> moreEvident x y)"
  using assms by blast

end
