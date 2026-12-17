theory Moral_Acquisition
  imports Moral_Conditions
begin

lemma capacity_for_happiness:
  fixes grasps desires withinCapacity :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and canBeHappy :: "'p \<Rightarrow> bool"
    and p :: "'p"
    and completeGood :: "'g"
  assumes "grasps p completeGood"
    "desires p completeGood"
    "\<forall> x g. grasps x g \<longrightarrow> desires x g \<longrightarrow> withinCapacity x g"
    "\<forall> x. withinCapacity x completeGood \<longrightarrow> canBeHappy x"
  shows "canBeHappy p"
  using assms by blast

lemma one_object_unequal_fruition:
  fixes object :: "'p \<Rightarrow> 'g"
    and betterDisposed enjoysMore happier :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and god :: "'g"
    and p other :: "'p"
  assumes "\<forall> x. object x = god"
    "betterDisposed p other"
    "\<forall> x y. betterDisposed x y \<longrightarrow> enjoysMore x y"
    "\<forall> x y. enjoysMore x y \<longrightarrow> happier x y"
  shows "object p = object other \<and> happier p other"
  using assms by metis

lemma mortality_leaves_desire_unfulfilled:
  fixes present perfect :: "'p \<Rightarrow> bool"
    and wantsLasting keeps :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and life :: "'g"
    and p :: "'p"
  assumes "\<forall> x. present x \<longrightarrow> \<not> keeps x life"
    "wantsLasting p life"
    "\<forall> x g. perfect x \<longrightarrow> wantsLasting x g \<longrightarrow> keeps x g"
    "present p"
  shows "\<not> perfect p"
  using assms by blast

lemma security_of_perfect_happiness:
  fixes happy assured canLose error :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. happy x \<longrightarrow> assured x"
    "\<forall> x. assured x \<longrightarrow> canLose x \<longrightarrow> error x"
    "\<forall> x. happy x \<longrightarrow> \<not> error x"
    "happy p"
  shows "\<not> canLose p"
  using assms by blast

lemma nature_cannot_attain_vision:
  fixes creature naturalHappiness seesNaturally withinCreatedMode :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "creature p"
    "\<forall> x. creature x \<longrightarrow> seesNaturally x \<longrightarrow> withinCreatedMode x"
    "\<forall> x. creature x \<longrightarrow> \<not> withinCreatedMode x"
    "\<forall> x. naturalHappiness x \<longrightarrow> seesNaturally x"
  shows "\<not> naturalHappiness p"
  using assms by blast

lemma only_god_confers_perfect_happiness:
  fixes creature :: "'agent \<Rightarrow> bool"
    and naturalEffect :: "'good \<Rightarrow> bool"
    and confers :: "'agent \<Rightarrow> 'good \<Rightarrow> bool"
    and source god :: "'agent"
    and happiness :: "'good"
  assumes "source = god \<or> creature source"
    "\<forall> x g. creature x \<longrightarrow> confers x g \<longrightarrow> naturalEffect g"
    "\<not> naturalEffect happiness"
    "confers source happiness"
  shows "source = god"
  using assms by blast

lemma preceding_action_in_the_ordained_order:
  fixes creature natural attains priorAct :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. attains x \<longrightarrow> \<not> priorAct x \<longrightarrow> natural x"
    "\<forall> x. creature x \<longrightarrow> \<not> natural x"
    "creature p"
    "attains p"
  shows "priorAct p"
  using assms by blast

lemma desire_under_two_descriptions:
  fixes wantsFullness wantsHappiness knowsObject wantsObject :: "'p \<Rightarrow> bool"
  assumes "\<forall> x. wantsFullness x"
    "\<forall> x. wantsFullness x \<longrightarrow> wantsHappiness x"
    "\<forall> x. wantsObject x \<longrightarrow> knowsObject x"
    "\<exists> x. \<not> knowsObject x"
  shows "(\<forall> x. wantsHappiness x) \<and> (\<exists> x. \<not> wantsObject x)"
  using assms by blast

end
