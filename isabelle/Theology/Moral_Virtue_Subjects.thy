theory Moral_Virtue_Subjects
  imports Moral_Virtue
begin

lemma virtue_inheres_in_the_power_it_perfects:
  fixes virtue :: "'h \<Rightarrow> bool"
    and power :: "'p \<Rightarrow> bool"
    and perfects inheres :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and v :: "'h"
  assumes "virtue v"
    "\<forall> h. virtue h \<longrightarrow> (\<exists> p. power p \<and> perfects h p)"
    "\<forall> h p. perfects h p \<longrightarrow> inheres h p"
  shows "\<exists> p. power p \<and> inheres v p"
  using assms by blast

lemma one_principal_subject_multiple_effects:
  fixes primarySubject :: "'h \<Rightarrow> 'p"
    and reaches :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and v :: "'h"
    and main subordinate :: "'p"
  assumes "primarySubject v = main"
    "reaches v subordinate"
    "main \<noteq> subordinate"
  shows "reaches v subordinate \<and> primarySubject v \<noteq> subordinate"
  using assms by metis

lemma skill_grants_ability_without_guaranteeing_good_use:
  fixes trained canSpeakWell speaksWell :: "'p \<Rightarrow> bool"
    and grammarian :: "'p"
  assumes "trained grammarian"
    "\<forall> p. trained p \<longrightarrow> canSpeakWell p"
    "\<not> speaksWell grammarian"
  shows "canSpeakWell grammarian \<and> \<not> (\<forall> p. canSpeakWell p \<longrightarrow> speaksWell p)"
  using assms by blast

lemma sensitive_power_must_share_in_rational_order:
  fixes perfect :: "'a \<Rightarrow> bool"
    and directs serves :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and disposed :: "'p \<Rightarrow> bool"
    and a :: "'a"
    and reason appetite :: "'p"
  assumes "perfect a"
    "directs reason a"
    "serves appetite a"
    "\<forall> x p. perfect x \<longrightarrow> directs p x \<longrightarrow> disposed p"
    "\<forall> x p. perfect x \<longrightarrow> serves p x \<longrightarrow> disposed p"
  shows "disposed reason \<and> disposed appetite"
  using assms by blast

lemma trained_memory_is_annexed_to_intellectual_habit:
  fixes memoryPractice habitualOrdered subordinate principalVirtue :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "memoryPractice h"
    "\<forall> x. memoryPractice x \<longrightarrow> habitualOrdered x"
    "\<forall> x. memoryPractice x \<longrightarrow> subordinate x"
    "\<forall> x. principalVirtue x \<longrightarrow> \<not> subordinate x"
  shows "habitualOrdered h \<and> \<not> principalVirtue h"
  using assms by blast

lemma will_needs_virtue_for_goods_beyond_its_proportion:
  fixes native requiresVirtue :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and divineGood :: "'g"
    and p :: "'p"
  assumes "\<not> native p divineGood"
    "\<forall> x g. \<not> requiresVirtue x g \<longrightarrow> native x g"
  shows "requiresVirtue p divineGood"
  using assms by blast

end
