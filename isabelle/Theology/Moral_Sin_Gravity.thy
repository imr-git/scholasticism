theory Moral_Sin_Gravity
  imports Moral_Sin_Species
begin

lemma two_vices_can_tend_to_incompatible_objects:
  fixes pursues hoards squanders :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "pursues a \<and> hoards a"
    "\<forall> x. hoards x \<longrightarrow> \<not> squanders x"
  shows "\<not> (\<forall> x. pursues x \<longrightarrow> squanders x)"
  using assms by blast

lemma partial_privation_can_differ_in_degree:
  "\<exists>due first second :: nat. 0 < first \<and> first < second \<and> second < due \<and> due - second < due - first"
  by (rule exI[of _ 3], rule exI[of _ 1], rule exI[of _ 2]) simp

lemma the_goods_harmed_supply_a_primary_comparison:
  fixes harms :: "'a \<Rightarrow> 'g"
    and morePrincipal :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and bodilyInjury theft :: "'a"
  assumes "morePrincipal (harms bodilyInjury) (harms theft)"
    "\<forall> x y. morePrincipal (harms x) (harms y) \<longrightarrow> graver x y"
  shows "graver bodilyInjury theft"
  using assms by blast

lemma a_greater_virtue_can_exclude_a_lesser_fault:
  fixes checks :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and leadsTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and forestalls :: "'v \<Rightarrow> bool"
    and v :: "'v"
    and firstFault contrary :: "'a"
  assumes "forestalls v"
    "leadsTo firstFault contrary"
    "\<forall> h x y. forestalls h \<longrightarrow> leadsTo x y \<longrightarrow> checks h x"
  shows "checks v firstFault"
  using assms by blast

lemma the_strength_of_impulse_can_mitigate_culpability:
  fixes greaterPressure lessControl lessCulpable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and bodily spiritual :: "'a"
  assumes "greaterPressure bodily spiritual"
    "\<forall> x y. greaterPressure x y \<longrightarrow> lessControl x y"
    "\<forall> x y. lessControl x y \<longrightarrow> lessCulpable x y"
  shows "lessCulpable bodily spiritual"
  using assms by blast

lemma complete_involuntariness_excludes_sin:
  fixes culpable voluntary whollyInvoluntary :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "whollyInvoluntary a"
    "\<forall> x. whollyInvoluntary x \<longrightarrow> \<not> voluntary x"
    "\<forall> x. culpable x \<longrightarrow> voluntary x"
  shows "\<not> culpable a"
  using assms by blast

lemma quantity_can_aggravate_an_existing_wrong:
  fixes largerLoss graverTheft :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and theft :: "'a \<Rightarrow> bool"
    and large small :: "'a"
  assumes "theft large \<and> theft small"
    "largerLoss large small"
    "\<forall> x y. theft x \<longrightarrow> theft y \<longrightarrow> largerLoss x y \<longrightarrow> graverTheft x y"
  shows "graverTheft large small"
  using assms by blast

lemma a_consequence_outside_intent_and_foresight_need_not_aggravate:
  fixes intended foreseeable imputable aggravates :: "'a \<Rightarrow> bool"
    and consequence :: "'a"
  assumes "\<not> intended consequence \<and> \<not> foreseeable consequence"
    "\<forall> x. imputable x \<longrightarrow> intended x \<or> foreseeable x"
    "\<forall> x. aggravates x \<longrightarrow> imputable x"
  shows "\<not> aggravates consequence"
  using assms by blast

lemma an_injury_can_extend_beyond_its_immediate_recipient:
  fixes publicInjury harmsMany aggravating :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "publicInjury a"
    "\<forall> x. publicInjury x \<longrightarrow> harmsMany x"
    "\<forall> x. harmsMany x \<longrightarrow> aggravating x"
  shows "aggravating a"
  using assms by blast

lemma responsibility_of_office_can_aggravate_deliberate_fault:
  fixes guardsJustice violatesJustice breachesOffice aggravated :: "'a \<Rightarrow> bool"
    and official :: "'a"
  assumes "guardsJustice official"
    "violatesJustice official"
    "\<forall> x. guardsJustice x \<longrightarrow> violatesJustice x \<longrightarrow> breachesOffice x"
    "\<forall> x. breachesOffice x \<longrightarrow> aggravated x"
  shows "aggravated official"
  using assms by blast

end
