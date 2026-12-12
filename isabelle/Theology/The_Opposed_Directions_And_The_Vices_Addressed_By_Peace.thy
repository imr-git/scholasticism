theory The_Opposed_Directions_And_The_Vices_Addressed_By_Peace
  imports Moral_Fruits
begin

lemma opposition_within_human_acts_does_not_require_that_vices_be_called_fruits:
  fixes act fromTree natural fruit corruption :: "'a \<Rightarrow> bool"
  assumes "fromTree ripe \<and> fromTree blight" "natural ripe \<and> \<not> natural blight"
    "\<forall> x. fromTree x \<longrightarrow> (fruit x \<longleftrightarrow> natural x)" "\<forall> x. fromTree x \<longrightarrow> \<not> natural x \<longrightarrow> corruption x"
    "\<forall> x. fromTree x \<longrightarrow> act x"
  shows "(act ripe \<and> act blight) \<and> fruit ripe \<and> (corruption blight \<and> \<not> fruit blight)" using assms by blast

lemma one_virtue_can_oppose_more_than_one_distinct_failure:
  shows "\<exists> (right :: bool \<times> bool \<Rightarrow> bool) (excludes :: bool \<Rightarrow> (bool \<times> bool) \<Rightarrow> bool).
    right (True,True) \<and> excludes True (False,True) \<and> excludes True (True,False) \<and>
    (\<forall> x. excludes True x \<longrightarrow> \<not> right x) \<and> \<not> (\<forall> x y. excludes True x \<longrightarrow> excludes True y \<longrightarrow> x = y)"
  proof -
    let ?right = "\<lambda>x :: bool \<times> bool. fst x \<and> snd x"
    let ?opposes = "\<lambda>v (x :: bool \<times> bool). v \<and> \<not> (fst x \<and> snd x)"
    have different: "(False,True) \<noteq> (True,False)" by simp
    have first: "?opposes True (False,True)" by simp
    have second: "?opposes True (True,False)" by simp
    have several: "\<not> (\<forall> x y. ?opposes True x \<longrightarrow> ?opposes True y \<longrightarrow> x = y)"
      using first second different by blast
    show ?thesis
      apply (rule exI[where x="?right"], rule exI[where x="?opposes"])
      using first second several by simp
  qed

lemma an_upward_orientation_excludes_the_contrary_turn_under_the_same_description:
  fixes spiritual flesh upward downward sensible :: "'a \<Rightarrow> bool"
  assumes "spiritual work \<and> sensible work" "\<forall> x. spiritual x \<longrightarrow> upward x" "\<forall> x. flesh x \<longrightarrow> downward x"
    "\<forall> x. upward x \<longrightarrow> \<not> downward x"
  shows "(sensible work \<and> \<not> flesh work) \<and> \<not> (\<forall> x. sensible x \<longrightarrow> flesh x)"
  using a_work_cannot_follow_both_opposed_orders_in_the_same_respect[where spiritFruit=spiritual and fleshly=flesh
    and turnsUp=upward and turnsAway=downward and a=work] assms by blast

lemma a_displaced_correspondence_in_the_list_can_still_express_an_opposition:
  fixes placeF :: "'f \<Rightarrow> nat" and placeV :: "'v \<Rightarrow> nat" and opposed :: "'f \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "opposed peace idolatry" "placeF peace = placeV thirdVice" "placeV thirdVice \<noteq> placeV idolatry"
  shows "(\<exists> f v. opposed f v \<and> placeF f \<noteq> placeV v) \<and> \<not> (\<forall> f v. opposed f v \<longrightarrow> placeF f = placeV v)"
  using assms by metis

lemma peace_in_oneself_and_three_responses_to_fault_in_others_can_address_the_same_vice:
  fixes social :: "'v \<Rightarrow> bool" and within towardOther :: "'r \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "social hostility" "\<forall> v. social v \<longrightarrow> within peace v"
    "\<forall> v. social v \<longrightarrow> towardOther patience v \<and> towardOther kindness v \<and> towardOther goodness v"
    "patience \<noteq> kindness"
  shows "within peace hostility \<and> towardOther goodness hostility \<and>
    (\<exists> a b. a \<noteq> b \<and> towardOther a hostility \<and> towardOther b hostility)"
  using assms by blast

end
