theory Patience_And_Sorrow
  imports Scale_And_Proportion
begin

lemma patience_preserves_a_rational_good_by_resisting_displacing_sorrow:
  fixes bearsSorrowForGood maintainsRationalGood goodAct :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "bearsSorrowForGood endurance"
    "\<forall> a. bearsSorrowForGood a \<longrightarrow> maintainsRationalGood a"
    "\<forall> a. maintainsRationalGood a \<longrightarrow> goodAct a"
  shows "goodAct endurance"
  using assms by blast

lemma a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle:
  fixes producesRightOrder protectsRightOrder :: "'v \<Rightarrow> bool"
    and priorInOrder :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice patience :: "'v"
  assumes "producesRightOrder justice"
    "protectsRightOrder patience"
    "\<forall> v w. producesRightOrder v \<longrightarrow> protectsRightOrder w \<longrightarrow> priorInOrder v w"
  shows "priorInOrder justice patience"
  using assms by (rule producing_the_good_of_order_and_preserving_it_have_different_priority)

lemma patience_ordered_to_grace_depends_on_charity_in_the_articles_argument:
  fixes prefersGraceThroughLoss hasCharity aidedByGrace :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prefersGraceThroughLoss person"
    "\<forall> p. prefersGraceThroughLoss p \<longrightarrow> hasCharity p"
    "\<forall> p. hasCharity p \<longrightarrow> aidedByGrace p"
  shows "aidedByGrace person"
  using assms by blast

lemma patience_extends_beyond_the_proper_subject_of_fortitude:
  fixes requiresPatience mortalDanger :: "'a \<Rightarrow> bool"
    and hardship :: "'a"
  assumes "requiresPatience hardship"
    "\<not> mortalDanger hardship"
  shows "\<not> (\<forall> a. requiresPatience a \<longrightarrow> mortalDanger a)"
  using assms by (rule patience_can_extend_to_hardships_outside_mortal_danger)

lemma delay_of_a_hoped_for_good_can_generate_a_sorrow_to_be_borne:
  fixes delaysDesiredGood givesRiseToSorrow callsForPatience :: "'a \<Rightarrow> bool"
    and waiting :: "'a"
  assumes "delaysDesiredGood waiting"
    "\<forall> a. delaysDesiredGood a \<longrightarrow> givesRiseToSorrow a"
    "\<forall> a. givesRiseToSorrow a \<longrightarrow> callsForPatience a"
  shows "callsForPatience waiting"
  using assms by blast

end
