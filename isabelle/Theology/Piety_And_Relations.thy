theory Piety_And_Relations
  imports Spiritual_Goods_And_Sale
begin

lemma descent_from_common_parents_extends_the_scope_of_familial_piety:
  fixes sharesParent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and isKinsman liesWithinPiety :: "'p \<Rightarrow> bool"
    and speaker relative :: "'p"
  assumes "sharesParent speaker relative"
    "\<forall> q. sharesParent speaker q \<longrightarrow> isKinsman q"
    "\<forall> q. isKinsman q \<longrightarrow> liesWithinPiety q"
  shows "liesWithinPiety relative"
  using assms by blast

lemma need_can_add_support_to_the_honor_owed_a_parent:
  fixes parent inNeed owedHonor owedSupport :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "parent person"
    "inNeed person"
    "\<forall> p. parent p \<longrightarrow> owedHonor p"
    "\<forall> p. parent p \<longrightarrow> inNeed p \<longrightarrow> owedSupport p"
  shows "owedHonor person \<and> owedSupport person"
  using assms by blast

lemma a_connatural_principle_gives_piety_its_proper_kind_of_debt:
  fixes proximateOrigin properPietalDebt owesDistinctService :: "'p \<Rightarrow> bool"
    and parent :: "'p"
  assumes "proximateOrigin parent"
    "\<forall> p. proximateOrigin p \<longrightarrow> properPietalDebt p"
    "\<forall> p. properPietalDebt p \<longrightarrow> owesDistinctService p"
  shows "owesDistinctService parent"
  using assms by blast

lemma an_apparent_duty_to_parents_falls_outside_piety_if_it_obstructs_divine_service:
  fixes actOfPiety respectsDivineService obstructsDivineService :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "\<forall> a. actOfPiety a \<longrightarrow> respectsDivineService a"
    "\<forall> a. obstructsDivineService a \<longrightarrow> \<not> respectsDivineService a"
    "obstructsDivineService demand"
  shows "\<not> actOfPiety demand"
  using assms by blast

end
