theory Moral_Sorrow_Causes
  imports Moral_Sorrow
begin

lemma present_evil_as_object_lost_good_as_its_basis:
  fixes grievesAt :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and deprives :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and suitable :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and evil :: "'g"
  assumes "grievesAt p evil"
    "\<forall> x e. grievesAt x e \<longrightarrow> (\<exists> g. suitable x g \<and> deprives e g)"
  shows "\<exists> g. grievesAt p evil \<and> suitable p g \<and> deprives evil g"
  using assms by blast

lemma thwarted_desire_can_cause_sorrow:
  fixes desires :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and prevents :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and contrary grievesAt :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
    and e :: "'e"
  assumes "desires p g"
    "prevents e g"
    "\<forall> x y z. desires x y \<longrightarrow> prevents z y \<longrightarrow> contrary x z"
    "\<forall> x z. contrary x z \<longrightarrow> grievesAt x z"
  shows "grievesAt p e"
  using assms by blast

lemma loss_of_unity_as_cause_of_sorrow:
  fixes unifies perfects desired :: "'g \<Rightarrow> bool"
    and lossPainful :: "'g \<Rightarrow> bool"
    and unity :: "'g"
  assumes "unifies unity"
    "\<forall> x. unifies x \<longrightarrow> perfects x"
    "\<forall> x. perfects x \<longrightarrow> desired x"
    "\<forall> x. desired x \<longrightarrow> lossPainful x"
  shows "lossPainful unity"
  using assms by blast

lemma superior_power_causes_grief_under_resistance:
  fixes forced resists consents oppressionGrief :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "\<forall> x y. oppressionGrief x y \<longrightarrow> forced x y \<and> resists x y"
    "consents p e"
    "\<forall> x y. consents x y \<longrightarrow> \<not> resists x y"
  shows "\<not> oppressionGrief p e"
  using assms by blast

end
