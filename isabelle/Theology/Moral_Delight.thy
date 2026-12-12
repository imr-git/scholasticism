theory Moral_Delight
  imports Moral_Desire
begin

lemma sensible_perception_of_attainment:
  fixes perceivesAttainment sensoryMotion properlyPassion :: "'a \<Rightarrow> bool"
    and x :: "'a"
  assumes "perceivesAttainment x"
    "\<forall> a. perceivesAttainment a \<longrightarrow> sensoryMotion a"
    "\<forall> a. sensoryMotion a \<longrightarrow> properlyPassion a"
  shows "properlyPassion x"
  using assms by blast

lemma delight_at_a_terminus_is_not_successive_in_itself:
  fixes atTerm involvesSuccession intrinsicallyTemporal :: "'a \<Rightarrow> bool"
    and x :: "'a"
  assumes "atTerm x"
    "\<forall> a. atTerm a \<longrightarrow> \<not> involvesSuccession a"
    "\<forall> a. intrinsicallyTemporal a \<longrightarrow> involvesSuccession a"
  shows "\<not> intrinsicallyTemporal x"
  using assms by blast

lemma pleasure_is_wider_than_joy:
  fixes pleasures rationalApproves rejoices :: "'p \<Rightarrow> bool"
    and animal :: "'p"
  assumes "pleasures animal"
    "\<not> rationalApproves animal"
    "\<forall> x. rejoices x \<longrightarrow> rationalApproves x"
  shows "\<not> (\<forall> x. pleasures x \<longrightarrow> rejoices x)"
  using assms by blast

lemma joy_in_intellectual_appetite:
  fixes rationallyKnown willAtRest joy bodilyPleasure requiresOrgan :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "rationallyKnown a \<and> willAtRest a"
    "\<forall> x. rationallyKnown x \<longrightarrow> willAtRest x \<longrightarrow> joy x"
    "\<not> requiresOrgan a"
    "\<forall> x. bodilyPleasure x \<longrightarrow> requiresOrgan x"
  shows "joy a \<and> \<not> bodilyPleasure a"
  using assms by blast

lemma intellectual_delight_in_its_own_operation:
  fixes greaterPerfection moreReflective greaterDelight :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and understanding sensation :: "'f"
  assumes "greaterPerfection understanding sensation"
    "moreReflective understanding sensation"
    "\<forall> x y. greaterPerfection x y \<longrightarrow> moreReflective x y \<longrightarrow> greaterDelight x y"
  shows "\<exists> f. greaterPerfection f sensation \<and> greaterDelight f sensation"
  using assms by blast

lemma sight_and_touch_under_distinct_aspects:
  fixes preferred :: "'r \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
    and sight touch :: "'f"
    and knowledge survival :: "'r"
  assumes "preferred knowledge sight touch"
    "preferred survival touch sight"
    "\<forall> r x y. preferred r x y \<longrightarrow> \<not> preferred r y x"
  shows "knowledge \<noteq> survival"
  using assms by metis

lemma individual_disposition_and_species_norm:
  fixes speciesFitting :: "'g \<Rightarrow> bool"
    and individuallyFitting pleases :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and fevered :: "'p"
    and g :: "'g"
  assumes "individuallyFitting fevered g"
    "\<not> speciesFitting g"
    "\<forall> p x. individuallyFitting p x \<longrightarrow> pleases p x"
  shows "pleases fevered g \<and> \<not> speciesFitting g"
  using assms by blast

lemma contrary_delights_from_contrary_ends:
  fixes rests :: "'a \<Rightarrow> 'g"
    and opposedEnds :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and p q :: "'a"
    and x y :: "'g"
  assumes "rests p = x"
    "rests q = y"
    "opposedEnds x y"
    "\<forall> a b. opposedEnds (rests a) (rests b) \<longrightarrow> contrary a b"
  shows "contrary p q"
  using assms by metis

end
