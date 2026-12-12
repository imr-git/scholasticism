theory Magnanimity_And_Honor
  imports Parts_Of_Fortitude
begin

lemma a_great_act_worthy_of_honor_and_honor_itself_play_different_roles:
  fixes worthyOf receives :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and deed :: "'a"
    and honor :: "'h"
  assumes "worthyOf deed honor"
    "\<not> receives deed honor"
  shows "\<not> (\<forall> a h. worthyOf a h \<longrightarrow> receives a h)"
  using assms by blast

lemma moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity:
  fixes measured great belongsToMagnanimity :: "'h \<Rightarrow> bool"
    and modestHonor :: "'h"
  assumes "measured modestHonor"
    "\<not> great modestHonor"
    "\<forall> h. belongsToMagnanimity h \<longrightarrow> great h"
  shows "\<exists> h. measured h \<and> \<not> belongsToMagnanimity h"
  using assms by blast

lemma reasoned_measure_in_great_honors_supplies_the_good_of_magnanimity:
  fixes proportionateToGreatHonor preservesReasonedGood goodAct :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "proportionateToGreatHonor response"
    "\<forall> a. proportionateToGreatHonor a \<longrightarrow> preservesReasonedGood a"
    "\<forall> a. preservesReasonedGood a \<longrightarrow> goodAct a"
  shows "goodAct response"
  using assms by blast

lemma a_special_virtue_about_honor_can_relate_to_all_virtues_indirectly:
  fixes honoredBy :: "'v \<Rightarrow> 'h \<Rightarrow> bool"
    and matterOfMagnanimity :: "'h \<Rightarrow> bool"
    and indirectlyConcerns :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. \<exists> h. honoredBy v h"
    "\<forall> v h. honoredBy v h \<longrightarrow> matterOfMagnanimity h"
    "\<forall> v h. honoredBy v h \<longrightarrow> matterOfMagnanimity h \<longrightarrow> indirectlyConcerns v"
  shows "\<forall> v. indirectlyConcerns v"
  using assms by blast

lemma firmness_in_a_lesser_difficulty_explains_the_alliance_with_fortitude:
  fixes steadyAboutArduous treatsMortalDanger alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "steadyAboutArduous magnanimity"
    "\<not> treatsMortalDanger magnanimity"
    "\<forall> v. steadyAboutArduous v \<longrightarrow> (\<not> treatsMortalDanger v) \<longrightarrow> alliedToFortitude v"
  shows "alliedToFortitude magnanimity"
  using assms by blast

lemma credible_promised_assistance_can_strengthen_hope:
  fixes trustsPromisedHelp firmlyHopes confident :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsPromisedHelp person"
    "\<forall> p. trustsPromisedHelp p \<longrightarrow> firmlyHopes p"
    "\<forall> p. firmlyHopes p \<longrightarrow> confident p"
  shows "confident person"
  using assms by blast

lemma removing_fear_can_assist_magnanimity_by_removing_an_impediment_to_hope:
  fixes secure freeOfParalyzingFear facesHopeObstacle :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "secure person"
    "\<forall> p. secure p \<longrightarrow> freeOfParalyzingFear p"
    "\<forall> p. facesHopeObstacle p \<longrightarrow> \<not> freeOfParalyzingFear p"
  shows "\<not> facesHopeObstacle person"
  using assms by blast

lemma external_goods_can_aid_execution_without_constituting_the_virtue:
  fixes hasMeans canExecute :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and goodWork :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and work :: "'a"
  assumes "hasMeans person work"
    "goodWork work"
    "\<forall> p a. hasMeans p a \<longrightarrow> goodWork a \<longrightarrow> canExecute p a"
  shows "canExecute person work"
  using assms by blast

end
