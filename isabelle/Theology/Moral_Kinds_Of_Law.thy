theory Moral_Kinds_Of_Law
  imports Moral_Law
begin

lemma divine_providence_implies_an_eternal_rule:
  fixes governsUniverse ruleOfLaw divineReason eternallyConceived :: "'r \<Rightarrow> bool"
    and r :: "'r"
  assumes "governsUniverse r \<and> divineReason r"
    "\<forall> x. governsUniverse x \<longrightarrow> ruleOfLaw x"
    "\<forall> x. divineReason x \<longrightarrow> eternallyConceived x"
  shows "ruleOfLaw r \<and> eternallyConceived r"
  using assms by blast

lemma rational_participation_in_eternal_law_accounts_for_natural_law:
  fixes rationalShare discerningGood directsSelf :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "rationalShare a"
    "\<forall> x. rationalShare x \<longrightarrow> discerningGood x"
    "\<forall> x. discerningGood x \<longrightarrow> directsSelf x"
  shows "directsSelf a"
  using assms by blast

lemma particular_determination_can_be_human_law:
  assumes "rational_ordinance ord" "for_common_good ord" "by_custodian ord" "promulgated ord"
  shows "is_law ord"
  using promulgation_is_required[OF assms(1-3)] assms(4) by blast

lemma revealed_direction_is_needed_for_the_supernatural_end:
  fixes directsToGlory merelyNatural revealed :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "directsToGlory rule"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> directsToGlory x"
    "merelyNatural rule \<or> revealed rule"
  shows "revealed rule"
  using assms by blast

lemma two_stages_of_one_divine_law_differ_in_mode_of_direction:
  fixes mode :: "'l \<Rightarrow> 'm"
    and oldLaw newLaw :: "'l"
    and fear love :: "'m"
  assumes "mode oldLaw = fear"
    "mode newLaw = love"
    "fear \<noteq> love"
  shows "oldLaw \<noteq> newLaw"
  using assms by metis

lemma the_fomes_has_the_name_of_law_only_under_a_penal_description:
  fixes opposesReason directlyRational penalConsequence :: "'i \<Rightarrow> bool"
    and fomes :: "'i"
  assumes "opposesReason fomes"
    "penalConsequence fomes"
    "\<forall> x. directlyRational x \<longrightarrow> \<not> opposesReason x"
  shows "penalConsequence fomes \<and> \<not> directlyRational fomes"
  using assms by blast

end
