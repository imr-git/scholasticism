theory Moral_Cause_Of_Grace
  imports Moral_Grace_Divisions
begin

lemma no_created_agent_principally_causes_participation_in_divine_nature:
  fixes created canCommunicateDivineNature causesGracePrincipally :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "created a"
    "\<forall> x. created x \<longrightarrow> \<not> canCommunicateDivineNature x"
    "\<forall> x. causesGracePrincipally x \<longrightarrow> canCommunicateDivineNature x"
  shows "\<not> causesGracePrincipally a"
  using assms by blast

lemma preparation_can_be_both_free_and_divinely_moved:
  fixes prepares freelyActs turnsToGod divinelyMoved :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "prepares a"
    "\<forall> x. prepares x \<longrightarrow> freelyActs x"
    "\<forall> x. prepares x \<longrightarrow> turnsToGod x"
    "\<forall> x. turnsToGod x \<longrightarrow> divinelyMoved x"
  shows "freelyActs a \<and> divinelyMoved a"
  using assms by blast

lemma an_infallibly_intended_gift_need_not_be_coerced:
  fixes intendedGift receives free coercion :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "intendedGift a"
    "\<forall> x. intendedGift x \<longrightarrow> receives x"
    "free a"
    "\<forall> x. coercion x \<longrightarrow> \<not> free x"
  shows "receives a \<and> \<not> coercion a"
  using assms by blast

lemma a_common_end_permits_diverse_measures_of_grace:
  fixes endOf :: "'p \<Rightarrow> 'g"
    and measure :: "'p \<Rightarrow> 'd"
    and a b :: "'p"
  assumes "endOf a = endOf b"
    "measure a \<noteq> measure b"
  shows "\<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> measure x = measure y)"
  using assms by blast

lemma ordinary_signs_of_grace_are_not_infallible_self_knowledge:
  fixes sign knowsPrinciple ordinaryCertainty :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sign a"
    "\<not> knowsPrinciple a"
    "\<forall> x. ordinaryCertainty x \<longrightarrow> knowsPrinciple x"
  shows "sign a \<and> \<not> ordinaryCertainty a"
  using assms by blast

end
