theory Moral_Law
  imports Moral_Venial_Effects
begin

lemma law_as_a_measure_belongs_to_reason:
  fixes law measuresActs ordersToEnd rational :: "'l \<Rightarrow> bool"
    and l :: "'l"
  assumes "law l"
    "\<forall> x. law x \<longrightarrow> measuresActs x"
    "\<forall> x. measuresActs x \<longrightarrow> ordersToEnd x"
    "\<forall> x. ordersToEnd x \<longrightarrow> rational x"
  shows "rational l"
  using assms by blast

lemma particular_laws_receive_their_character_from_the_common_good:
  fixes particularLaw participatesInCommonEnd commonGood :: "'l \<Rightarrow> bool"
    and l :: "'l"
  assumes "particularLaw l"
    "\<forall> x. particularLaw x \<longrightarrow> participatesInCommonEnd x"
    "\<forall> x. participatesInCommonEnd x \<longrightarrow> commonGood x"
  shows "commonGood l"
  using assms by blast

lemma legislation_belongs_to_the_community_or_its_custodian:
  fixes makesLaw ordersCommunity wholeCommunity custodian :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "makesLaw a"
    "\<forall> x. makesLaw x \<longrightarrow> ordersCommunity x"
    "\<forall> x. ordersCommunity x \<longrightarrow> wholeCommunity x \<or> custodian x"
  shows "wholeCommunity a \<or> custodian a"
  using assms by blast

record ordinance =
  rational_ordinance :: bool
  for_common_good :: bool
  by_custodian :: bool
  promulgated :: bool

definition is_law :: "ordinance \<Rightarrow> bool" where
  "is_law ord \<longleftrightarrow> rational_ordinance ord \<and> for_common_good ord \<and> by_custodian ord \<and> promulgated ord"

lemma promulgation_is_required:
  assumes "rational_ordinance ord" "for_common_good ord" "by_custodian ord"
  shows "is_law ord \<longleftrightarrow> promulgated ord"
  using assms by (simp add: is_law_def)

end
