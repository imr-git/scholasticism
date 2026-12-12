theory Sacrifice_And_Signs
  imports Adoration_And_Signs
begin

lemma sensible_offering_expresses_the_subjection_natural_reason_recognizes:
  fixes dependsOnHigher owesSign :: "'p \<Rightarrow> bool"
    and canOffer :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and person :: "'p"
  assumes "dependsOnHigher person"
    "\<forall> p. dependsOnHigher p \<longrightarrow> owesSign p"
    "\<forall> p. owesSign p \<longrightarrow> (\<exists> s. canOffer p s)"
  shows "\<exists> s. canOffer person s"
  using assms by blast

lemma the_addressee_of_the_outward_sacrifice_follows_the_inward_offering:
  fixes outwardTo inwardTo :: "'o \<Rightarrow> 'p \<Rightarrow> bool"
    and creatorAndEnd :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "\<forall> offering p. outwardTo offering p \<longrightarrow> inwardTo offering p"
    "\<forall> offering p. inwardTo offering p \<longrightarrow> creatorAndEnd p"
    "\<forall> p. creatorAndEnd p \<longrightarrow> p = god"
  shows "\<forall> offering p. outwardTo offering p \<longrightarrow> p = god"
  using assms by blast

lemma an_almsdeed_can_fall_under_the_extended_use_of_sacrifice:
  fixes benefitsPoor referredToWorship broadlySacrificial :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "benefitsPoor gift"
    "referredToWorship gift"
    "\<forall> a. referredToWorship a \<longrightarrow> broadlySacrificial a"
  shows "\<exists> a. benefitsPoor a \<and> broadlySacrificial a"
  using assms by blast

lemma a_universal_inward_offering_does_not_fix_each_outward_obligation:
  fixes owesInward governedByPrecept owesSpecifiedRite :: "'p \<Rightarrow> bool"
    and subject :: "'p"
  assumes "\<forall> p. owesInward p"
    "governedByPrecept subject"
    "\<forall> p. governedByPrecept p \<longrightarrow> owesSpecifiedRite p"
  shows "owesInward subject \<and> owesSpecifiedRite subject"
  using assms by blast

end
