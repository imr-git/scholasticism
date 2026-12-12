theory Moral_Intellectual_Virtues
  imports Moral_Virtue_Subjects
begin

lemma speculative_virtue_supplies_capacity_for_truth:
  fixes knows canConsider willsToConsider considering :: "'p \<Rightarrow> bool"
    and scholar :: "'p"
  assumes "knows scholar"
    "\<forall> p. knows p \<longrightarrow> canConsider p"
    "\<forall> p. considering p \<longrightarrow> willsToConsider p"
    "\<not> willsToConsider scholar"
  shows "canConsider scholar \<and> \<not> considering scholar"
  using assms by blast

lemma wisdom_judges_by_highest_causes:
  fixes knowsHighest resolves judgesUniversally :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "knowsHighest wisdom"
    "\<forall> h. knowsHighest h \<longrightarrow> resolves h"
    "\<forall> h. resolves h \<longrightarrow> judgesUniversally h"
  shows "judgesUniversally wisdom"
  using assms by blast

lemma craft_is_assessed_by_the_work:
  fixes workOf :: "'p \<Rightarrow> 'w"
    and quality :: "'w \<Rightarrow> 's"
    and craftAssessment :: "'p \<Rightarrow> 's"
    and p q :: "'p"
  assumes "\<forall> x. craftAssessment x = quality (workOf x)"
    "quality (workOf p) = quality (workOf q)"
  shows "craftAssessment p = craftAssessment q"
  using assms by metis

lemma art_and_prudence_require_different_dispositions:
  fixes craft rightAppetite prudent :: "'p \<Rightarrow> bool"
    and artisan :: "'p"
  assumes "craft artisan"
    "\<not> rightAppetite artisan"
    "\<forall> x. prudent x \<longrightarrow> rightAppetite x"
  shows "craft artisan \<and> \<not> prudent artisan"
  using assms by blast

lemma living_well_requires_prudence:
  fixes livesWell choosesWell rightEnd rightMeans prudent :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "livesWell p"
    "\<forall> x. livesWell x \<longrightarrow> choosesWell x"
    "\<forall> x. choosesWell x \<longrightarrow> rightEnd x \<and> rightMeans x"
    "\<forall> x. rightMeans x \<longrightarrow> prudent x"
  shows "rightEnd p \<and> prudent p"
  using assms by blast

lemma counsel_and_judgment_are_ordered_to_command:
  fixes perfectedAct :: "'h \<Rightarrow> 'a"
    and ordered :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and subordinate :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and counsel verdictHabit prudence :: "'h"
  assumes "ordered (perfectedAct counsel) (perfectedAct prudence)"
    "ordered (perfectedAct verdictHabit) (perfectedAct prudence)"
    "\<forall> x y. ordered (perfectedAct x) (perfectedAct y) \<longrightarrow> subordinate x y"
  shows "subordinate counsel prudence \<and> subordinate verdictHabit prudence"
  using assms by blast

end
