theory Moral_Virtue_Passion
  imports Moral_Virtue_Division
begin

lemma passion_as_movement_differs_from_the_habit:
  fixes passion episode abiding virtue :: "'d \<Rightarrow> bool"
    and x :: "'d"
  assumes "passion x"
    "\<forall> d. passion d \<longrightarrow> episode d"
    "\<forall> d. virtue d \<longrightarrow> abiding d"
    "\<forall> d. episode d \<longrightarrow> \<not> abiding d"
  shows "\<not> virtue x"
  using assms by blast

lemma ordered_sensitive_movement_remains_a_passion:
  fixes sensitive ordered disordered :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "sensitive movement"
    "ordered movement"
    "\<forall> a. ordered a \<longrightarrow> \<not> disordered a"
  shows "\<exists> a. sensitive a \<and> \<not> disordered a"
  using assms by blast

lemma moderate_sorrow_follows_reason:
  fixes sorrow followsReason compatible :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sorrow a"
    "followsReason a"
    "\<forall> x. followsReason x \<longrightarrow> compatible x"
  shows "\<not> (\<forall> x. sorrow x \<longrightarrow> \<not> compatible x)"
  using assms by blast

lemma will_can_be_ordered_without_sensitive_movement:
  fixes elicitedByWill rationallyOrdered moralMatter passion :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "elicitedByWill payment"
    "rationallyOrdered payment"
    "\<forall> x. rationallyOrdered x \<longrightarrow> moralMatter x"
    "\<forall> x. elicitedByWill x \<longrightarrow> \<not> passion x"
  shows "\<exists> a. moralMatter a \<and> \<not> passion a"
  using assms by blast

lemma virtue_of_passion_orders_sensitive_exercise:
  fixes exercised idle duePassion :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "exercised act"
    "\<forall> x. exercised x \<longrightarrow> duePassion x"
    "\<forall> x. idle x \<longrightarrow> \<not> duePassion x"
  shows "\<not> idle act"
  using assms by blast

end
