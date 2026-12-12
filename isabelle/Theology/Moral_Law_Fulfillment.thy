theory Moral_Law_Fulfillment
  imports Moral_New_Law
begin

lemma one_end_is_compatible_with_different_modes_of_formation:
  fixes endOf :: "'l \<Rightarrow> 'g"
    and mode :: "'l \<Rightarrow> 'm"
    and oldLaw newLaw :: "'l"
  assumes "endOf oldLaw = endOf newLaw"
    "mode oldLaw \<noteq> mode newLaw"
  shows "endOf oldLaw = endOf newLaw \<and> oldLaw \<noteq> newLaw"
  using assms by metis

lemma a_protective_counsel_can_fulfill_an_earlier_precept:
  fixes avoidsNeedlessOath avoidsOccasion safeguardsPrecept :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "avoidsNeedlessOath a"
    "\<forall> x. avoidsNeedlessOath x \<longrightarrow> avoidsOccasion x"
    "\<forall> x. avoidsOccasion x \<longrightarrow> safeguardsPrecept x"
  shows "safeguardsPrecept a"
  using assms by blast

lemma virtual_containment_differs_from_actual_presence:
  fixes prepares containsVirtually alreadyPresent :: "'s \<Rightarrow> bool"
    and oldState :: "'s"
  assumes "prepares oldState"
    "\<forall> x. prepares x \<longrightarrow> containsVirtually x"
    "\<not> alreadyPresent oldState"
  shows "containsVirtually oldState \<and> \<not> alreadyPresent oldState"
  using assms by blast

lemma outward_burden_and_inward_difficulty_are_distinct:
  fixes lighterOutward harderInward :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and oldLaw newLaw :: "'l"
  assumes "lighterOutward newLaw oldLaw"
    "harderInward newLaw oldLaw"
    "\<forall> x y. harderInward x y \<longrightarrow> \<not> harderInward y x"
  shows "\<not> (\<forall> x y. lighterOutward x y \<longrightarrow> harderInward y x)"
  using assms by blast

end
