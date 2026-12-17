theory Aquinas_Power
  imports Aquinas_Election
begin

lemma active_power_and_absence_of_passive_potency:
  fixes god :: "'e"
    and actual impartible passiveCapacity :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x f. actual x f \<longrightarrow> impartible x f)"
      "(\<forall> f. \<not> passiveCapacity god f)"
  shows "(\<forall> f. actual god f \<longrightarrow> impartible god f \<and> \<not> passiveCapacity god f)"
  using assms by blast

lemma unlimited_act_excludes_a_bound_on_power:
  fixes boundsPower boundsAct :: "'f \<Rightarrow> bool"
  assumes "(\<forall> b. boundsPower b \<longrightarrow> boundsAct b)"
      "(\<forall> b. \<not> boundsAct b)"
  shows "\<not> (\<exists> b. boundsPower b)"
  using assms by blast

lemma omnipotence_and_consistency_of_the_object:
  fixes contradictory intelligible achievable :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. achievable x \<longrightarrow> intelligible x)"
      "(\<forall> x. contradictory x \<longrightarrow> \<not> intelligible x)"
      "(\<forall> x. intelligible x \<longrightarrow> achievable x)"
  shows "((\<forall> x. intelligible x \<longrightarrow> achievable x)) \<and> ((\<forall> x. contradictory x \<longrightarrow> \<not> achievable x))"
  using assms by blast

lemma a_fixed_past_event_cannot_be_unhappened:
  fixes actualHistory :: "'e"
    and event :: "'f"
    and occurred :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and samePast :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "occurred actualHistory event"
      "(\<forall> w v f. samePast w v \<longrightarrow> occurred w f \<longrightarrow> occurred v f)"
  shows "\<not> (\<exists> h. samePast actualHistory h \<and> \<not> occurred h event)"
  using assms by blast

lemma other_fitting_orders_are_within_divine_power:
  fixes chosen other :: "'e"
    and fitting possible made :: "'e \<Rightarrow> bool"
  assumes "other \<noteq> chosen"
      "fitting other"
      "(\<forall> x. fitting x \<longrightarrow> possible x)"
      "(\<forall> x. made x \<longrightarrow> x = chosen)"
  shows "(\<exists> x. possible x \<and> \<not> made x)"
  using assms by blast

lemma essential_change_and_improvement_in_an_accident:
  fixes thing :: "'e"
    and essenceAfter essence :: "'e \<Rightarrow> 'f"
    and wiser unchangedKind :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. unchangedKind x \<longleftrightarrow> essenceAfter x = essence x)"
      "wiser thing \<and> essenceAfter thing = essence thing"
  shows "((\<forall> x. essenceAfter x \<noteq> essence x \<longrightarrow> \<not> unchangedKind x)) \<and> (wiser thing \<and> unchangedKind thing)"
  using assms by blast

lemma perfect_good_of_an_intellectual_nature:
  fixes god :: "'e"
    and understands :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and ownGood :: "'e \<Rightarrow> 'f"
    and lacksDueGood :: "'e \<Rightarrow> bool"
    and blessed :: "'e \<Rightarrow> bool"
  assumes "understands god (ownGood god)"
      "\<not> lacksDueGood god"
      "(\<forall> x. understands x (ownGood x) \<longrightarrow> \<not> lacksDueGood x \<longrightarrow> blessed x)"
  shows "blessed god"
  using assms by blast

lemma beatitude_considered_as_intellectual_act:
  fixes god :: "'e"
    and finalAct understanding being :: "'e \<Rightarrow> 'f"
  assumes "(\<forall> x. finalAct x = understanding x)"
      "understanding god = being god"
  shows "finalAct god = understanding god \<and> finalAct god = being god"
  using assms by simp

lemma one_object_and_created_acts_of_beatitude:
  fixes god :: "'e"
    and blessed creature :: "'e \<Rightarrow> bool"
    and objectOf :: "'e \<Rightarrow> 'e"
    and actOf :: "'e \<Rightarrow> 'f"
    and created :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. blessed x \<longrightarrow> objectOf x = god)"
      "(\<forall> x. creature x \<longrightarrow> created (actOf x))"
  shows "(\<forall> x. creature x \<longrightarrow> blessed x \<longrightarrow> objectOf x = god \<and> created (actOf x))"
  using assms by blast

lemma desirable_goods_preexist_in_divine_beatitude:
  fixes divineGood :: "'e"
    and good :: "'f \<Rightarrow> bool"
    and desiredIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and participatedFrom eminentlyIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> f x. desiredIn f x \<longrightarrow> good f)"
      "(\<forall> f. good f \<longrightarrow> participatedFrom f divineGood)"
      "(\<forall> f x. participatedFrom f x \<longrightarrow> eminentlyIn f x)"
  shows "(\<forall> f x. desiredIn f x \<longrightarrow> eminentlyIn f divineGood)"
  using assms by blast

end
