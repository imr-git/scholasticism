theory Moral_Essence_Of_Grace
  imports Moral_Need_For_Grace
begin

lemma divine_love_produces_a_good_in_the_recipient:
  fixes speciallyLoved willsEternalGood receivesSupernaturalGood :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "speciallyLoved a"
    "\<forall> x. speciallyLoved x \<longrightarrow> willsEternalGood x"
    "\<forall> x. willsEternalGood x \<longrightarrow> receivesSupernaturalGood x"
  shows "receivesSupernaturalGood a"
  using assms by blast

lemma an_abiding_principle_disposes_its_subject_for_supernatural_action:
  fixes orderedToGlory stablePrinciple supernaturalQuality :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "orderedToGlory a"
    "\<forall> x. orderedToGlory x \<longrightarrow> stablePrinciple x"
    "\<forall> x. stablePrinciple x \<longrightarrow> orderedToGlory x \<longrightarrow> supernaturalQuality x"
  shows "supernaturalQuality a"
  using assms by blast

lemma the_light_of_grace_differs_from_the_virtues_derived_from_it:
  fixes derivesFrom :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and grace virtue :: "'h"
  assumes "derivesFrom virtue grace"
    "\<forall> h. \<not> derivesFrom h h"
  shows "grace \<noteq> virtue"
  using assms by metis

lemma priority_to_the_powers_locates_grace_in_the_souls_essence:
  fixes subjectOf :: "'h \<Rightarrow> 's"
    and priorToPowers :: "'s \<Rightarrow> bool"
    and essence :: "'s"
    and grace :: "'h"
  assumes "priorToPowers (subjectOf grace)"
    "\<forall> s. priorToPowers s \<longrightarrow> s = essence"
  shows "subjectOf grace = essence"
  using assms by blast

end
