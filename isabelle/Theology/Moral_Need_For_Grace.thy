theory Moral_Need_For_Grace
  imports Moral_Gospel_Precepts
begin

lemma divine_motion_and_further_illumination_have_different_scopes:
  fixes understands divineMotion addedLight :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "understands ordinary"
    "\<forall> x. understands x \<longrightarrow> divineMotion x"
    "\<not> addedLight ordinary"
  shows "divineMotion ordinary \<and> \<not> addedLight ordinary"
  using assms by blast

lemma a_particular_natural_good_does_not_establish_self_sufficiency:
  fixes particularGood wounded needsHealing :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "particularGood agent"
    "wounded agent"
    "\<forall> x. wounded x \<longrightarrow> needsHealing x"
  shows "particularGood agent \<and> needsHealing agent"
  using assms by blast

lemma preference_for_private_good_impedes_natural_love_of_god_above_self:
  fixes privateFirst healed lovesGodAboveSelf :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "privateFirst a"
    "\<forall> x. privateFirst x \<longrightarrow> lovesGodAboveSelf x \<longrightarrow> healed x"
    "\<not> healed a"
  shows "\<not> lovesGodAboveSelf a"
  using assms by blast

lemma fulfilling_a_command_in_charity_requires_grace:
  fixes outward meetsInCharity hasCharity grace :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "outward a"
    "meetsInCharity a"
    "\<forall> x. meetsInCharity x \<longrightarrow> hasCharity x"
    "\<forall> x. hasCharity x \<longrightarrow> grace x"
  shows "outward a \<and> grace a"
  using assms by blast

lemma natural_acts_alone_do_not_merit_a_supernatural_end:
  fixes merelyNatural proportionateToGlory meritsGlory :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "merelyNatural act"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> proportionateToGlory x"
    "\<forall> x. meritsGlory x \<longrightarrow> proportionateToGlory x"
  shows "\<not> meritsGlory act"
  using assms by blast

lemma preparation_for_grace_itself_requires_divine_motion:
  fixes prepares turnsToGod divinelyMoved :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "prepares a"
    "\<forall> x. prepares x \<longrightarrow> turnsToGod x"
    "\<forall> x. turnsToGod x \<longrightarrow> divinelyMoved x"
  shows "divinelyMoved a"
  using assms by blast

lemma recovery_from_sin_requires_both_renewal_and_motion:
  fixes rises lightRestored turnsToGod habitualGift divineMotion :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "rises a"
    "\<forall> x. rises x \<longrightarrow> lightRestored x \<and> turnsToGod x"
    "\<forall> x. lightRestored x \<longrightarrow> habitualGift x"
    "\<forall> x. turnsToGod x \<longrightarrow> divineMotion x"
  shows "habitualGift a \<and> divineMotion a"
  using assms by blast

lemma particular_avoidability_is_not_joint_avoidability:
  "(\<forall>event :: bool. \<exists>course :: bool. course = event) \<and>
   \<not>(\<exists>course :: bool. \<forall>event :: bool. course = event)"
  by blast

lemma habitual_grace_does_not_remove_the_need_for_present_guidance:
  fixes inGrace limitedForesight needsDirection :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "inGrace person"
    "limitedForesight person"
    "\<forall> x. limitedForesight x \<longrightarrow> needsDirection x"
  shows "inGrace person \<and> needsDirection person"
  using assms by blast

lemma present_grace_is_distinct_from_final_perseverance:
  fixes grace continuesToEnd perseverance :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "grace person"
    "\<not> continuesToEnd person"
    "\<forall> x. perseverance x \<longrightarrow> continuesToEnd x"
  shows "\<not> (\<forall> x. grace x \<longrightarrow> perseverance x)"
  using assms by blast

end
