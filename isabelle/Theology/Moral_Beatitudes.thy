theory Moral_Beatitudes
  imports Moral_Gifts
begin

lemma beatitudes_are_acts_approaching_the_end:
  fixes operation advances groundsHope blessedInHope :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "operation a \<and> advances a"
    "\<forall> x. advances x \<longrightarrow> groundsHope x"
    "\<forall> x. groundsHope x \<longrightarrow> blessedInHope x"
  shows "operation a \<and> blessedInHope a"
  using assms by blast

lemma a_reward_can_begin_before_its_completion:
  fixes begins complete :: "'r \<Rightarrow> 's \<Rightarrow> bool"
    and present future :: "'s"
    and reward :: "'r"
  assumes "begins reward present \<and> \<not> complete reward present"
    "complete reward future"
  shows "begins reward present \<and> complete reward future \<and> present \<noteq> future"
  using assms by metis

lemma purity_and_peace_prepare_for_contemplation:
  fixes inwardOrder outwardJustice pure peaceful prepared :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "inwardOrder a \<and> outwardJustice a"
    "\<forall> x. inwardOrder x \<longrightarrow> pure x"
    "\<forall> x. outwardJustice x \<longrightarrow> peaceful x"
    "\<forall> x. pure x \<longrightarrow> peaceful x \<longrightarrow> prepared x"
  shows "prepared a"
  using assms by blast

lemma the_peacemakers_reward_fits_imitation_of_god:
  fixes makesPeace imitatesUnity fittingFiliation :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "makesPeace a"
    "\<forall> x. makesPeace x \<longrightarrow> imitatesUnity x"
    "\<forall> x. imitatesUnity x \<longrightarrow> fittingFiliation x"
  shows "fittingFiliation a"
  using assms by blast

end
