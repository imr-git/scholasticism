theory Justice_In_Act_And_Omission
  imports Justice_And_Loans
begin

lemma establishing_and_preserving_an_equality_are_complementary_offices:
  fixes repaired preserved equal :: "'s \<Rightarrow> bool"
    and presentState nextState :: "'s"
  assumes "repaired presentState"
    "\<forall> s. repaired s \<longrightarrow> equal s"
    "preserved nextState"
    "equal presentState \<longrightarrow> preserved nextState \<longrightarrow> equal nextState"
  shows "equal presentState \<and> equal nextState"
  using assms by blast

lemma transgression_of_a_prohibition_requires_crossing_a_set_limit:
  fixes crossedProhibitedLimit transgression :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> crossedProhibitedLimit act"
    "\<forall> a. transgression a \<longrightarrow> crossedProhibitedLimit a"
  shows "\<not> transgression act"
  using assms by blast

lemma failure_to_do_an_optional_good_is_not_an_omission_of_a_due_good:
  fixes leftUndone due culpableOmission :: "'a \<Rightarrow> bool"
    and optionalAct :: "'a"
  assumes "leftUndone optionalAct"
    "\<not> due optionalAct"
    "\<forall> a. culpableOmission a \<longrightarrow> due a"
  shows "leftUndone optionalAct \<and> \<not> culpableOmission optionalAct"
  using assms by blast

lemma contrariety_entails_absence_without_the_converse:
  fixes contraryToVirtue lacksAct :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "lacksAct omission"
    "\<not> contraryToVirtue omission"
    "\<forall> a. contraryToVirtue a \<longrightarrow> lacksAct a"
  shows "(\<forall> a. contraryToVirtue a \<longrightarrow> lacksAct a) \<and> \<not> (\<forall> a. lacksAct a \<longrightarrow> contraryToVirtue a)"
  using assms by blast

end
