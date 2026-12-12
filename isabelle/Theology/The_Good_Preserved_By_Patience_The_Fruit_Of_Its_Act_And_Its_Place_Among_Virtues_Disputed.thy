theory The_Good_Preserved_By_Patience_The_Fruit_Of_Its_Act_And_Its_Place_Among_Virtues_Disputed
  imports Moral_Virtues_In_Glory Moral_Fruits Frugality_The_Measure_Of_The_Work_And_The_Motive_Of_Display_Disputed
begin

lemma the_absence_of_adversity_in_glory_excludes_patience_as_a_virtue_only_if_the_same_material_act_must_remain:
  fixes perfectedPatience enduresAdversity :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> enduresAdversity blessed"
    "\<forall> p. perfectedPatience p \<longrightarrow> enduresAdversity p"
  shows "\<not> perfectedPatience blessed"
  using assms by blast

lemma bearing_hardship_for_gain_supplies_an_outward_resemblance_to_patience_without_the_good_end_of_the_choice:
  fixes outwardEndurance choosesDueEnd fromPatience :: "'a \<Rightarrow> bool"
    and pursuit :: "'a"
  assumes "outwardEndurance pursuit"
    "\<not> choosesDueEnd pursuit"
    "\<forall> a. fromPatience a \<longrightarrow> choosesDueEnd a"
  shows "\<exists> a. outwardEndurance a \<and> \<not> fromPatience a"
  by (rule the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue[where act=pursuit and appearsCourageous=outwardEndurance and choosesDueEnd=choosesDueEnd and fromVirtue=fromPatience]) (use assms in auto)+

lemma pauls_listing_of_patience_as_a_fruit_excludes_a_virtue_only_if_the_word_names_one_identical_item_in_both_uses:
  fixes fruit virtue :: "'x \<Rightarrow> bool"
    and namedInGalatians namedAsHabit :: "'x"
  assumes "fruit namedInGalatians"
    "\<forall> x. fruit x \<longrightarrow> \<not> virtue x"
    "namedAsHabit = namedInGalatians"
  shows "\<not> virtue namedAsHabit"
  using assms by blast

lemma augustines_account_of_bearing_evil_for_a_good_gives_a_reason_to_count_it_as_virtuous:
  fixes bearsSorrowForGood keepsGood goodAct :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "bearsSorrowForGood endurance"
    "\<forall> a. bearsSorrowForGood a \<longrightarrow> keepsGood a"
    "\<forall> a. keepsGood a \<longrightarrow> goodAct a"
  shows "goodAct endurance"
  by (rule patience_preserves_a_rational_good_by_resisting_displacing_sorrow[where endurance=endurance and bearsSorrowForGood=bearsSorrowForGood and maintainsRationalGood=keepsGood and goodAct=goodAct]) (use assms in auto)+

lemma the_end_attained_through_patience_can_remain_in_glory_when_the_suffering_through_which_it_was_sought_has_ceased:
  fixes adheresToEnd attainsRationalGood adverseMaterial :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "adheresToEnd blessed"
    "\<forall> a. adheresToEnd a \<longrightarrow> attainsRationalGood a"
    "\<not> adverseMaterial blessed"
  shows "attainsRationalGood blessed \<and> \<not> adverseMaterial blessed"
  by (rule formal_rational_order_can_persist_without_earthly_struggle[where blessed=blessed and adheres=adheresToEnd and rationalOrder=attainsRationalGood and mortalDanger=adverseMaterial]) (use assms in auto)+

lemma endurance_chosen_in_order_to_commit_a_wrong_fails_augustines_preference_for_bearing_harm_over_doing_wrong:
  fixes bearsHardship seeksToDoWrong prefersToAvoidWrong truePatience :: "'a \<Rightarrow> bool"
    and pursuit :: "'a"
  assumes "bearsHardship pursuit"
    "seeksToDoWrong pursuit"
    "\<forall> a. seeksToDoWrong a \<longrightarrow> \<not> prefersToAvoidWrong a"
    "\<forall> a. truePatience a \<longrightarrow> prefersToAvoidWrong a"
  shows "bearsHardship pursuit \<and> \<not> truePatience pursuit"
  using assms by blast

lemma a_delightful_act_of_patience_can_be_counted_as_a_fruit_of_the_spirit:
  fixes fromSpirit fitting delightful finalAct fruit :: "'a \<Rightarrow> bool"
    and patientAct :: "'a"
  assumes "fromSpirit patientAct \<and> fitting patientAct \<and> finalAct patientAct"
    "\<forall> a. fitting a \<longrightarrow> delightful a"
    "\<forall> a. fromSpirit a \<longrightarrow> finalAct a \<longrightarrow> delightful a \<longrightarrow> fruit a"
  shows "fruit patientAct"
  by (rule a_spiritual_fruit_is_an_operation_of_its_principle[where a=patientAct and producedBySpirit=fromSpirit and fitting=fitting and delightful=delightful and finalAct=finalAct and fruit=fruit]) (use assms in auto)+

lemma the_perfect_work_in_james_establishes_supremacy_only_if_perfection_in_one_respect_exhausts_the_ranking:
  fixes perfectInAdversity supreme :: "'v \<Rightarrow> bool"
    and patience :: "'v"
  assumes "perfectInAdversity patience"
    "\<forall> v. perfectInAdversity v \<longrightarrow> supreme v"
  shows "supreme patience"
  using assms by blast

lemma lukes_promise_of_possessing_ones_soul_requires_a_further_comparison_before_it_determines_the_highest_virtue:
  fixes preservesPossession supreme :: "'v \<Rightarrow> bool"
    and patience :: "'v"
  assumes "preservesPossession patience"
    "\<forall> v. preservesPossession v \<longrightarrow> supreme v"
  shows "supreme patience"
  using assms by blast

lemma gregorys_root_and_guardian_metaphor_would_establish_priority_only_if_guardianship_meant_direct_causation:
  fixes guardsOthers causesOthers principal :: "'v \<Rightarrow> bool"
    and patience :: "'v"
  assumes "guardsOthers patience"
    "\<forall> v. guardsOthers v \<longrightarrow> causesOthers v"
    "\<forall> v. causesOthers v \<longrightarrow> principal v"
  shows "principal patience"
  using assms by blast

lemma the_four_principal_virtues_and_the_priority_of_direct_constitution_yield_a_comparison_above_patience:
  fixes produces protects :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice patience :: "'v"
  assumes "produces justice"
    "protects patience"
    "\<forall> v w. produces v \<longrightarrow> protects w \<longrightarrow> prior v w"
  shows "prior justice patience"
  by (rule a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle[where justice=justice and patience=patience and producesRightOrder=produces and protectsRightOrder=protects and priorInOrder=prior]) (use assms in auto)+

datatype adversity_difficulty = Adversity_Sorrow | Adversity_Anger | Adversity_Hatred | Adversity_Unjust_Harm
fun adversity_place :: "adversity_difficulty \<Rightarrow> nat" where
  "adversity_place Adversity_Sorrow = 0" | "adversity_place Adversity_Anger = 1"
| "adversity_place Adversity_Hatred = 2" | "adversity_place Adversity_Unjust_Harm = 3"

lemma the_priority_of_sorrow_in_a_possible_sequence_of_adverse_reactions_explains_the_qualified_perfection_of_patience:
  "adversity_place Adversity_Sorrow \<le> adversity_place d \<and> (adversity_place d = adversity_place Adversity_Sorrow \<longrightarrow> d = Adversity_Sorrow)"
  by (cases d; simp)

lemma the_possession_of_ones_soul_in_luke_can_be_read_as_quiet_governance_when_disturbing_sorrow_is_restrained:
  fixes preventsDisturbance quietGovernance hasPossession :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "preventsDisturbance person"
    "\<forall> p. preventsDisturbance p \<longrightarrow> quietGovernance p"
    "\<forall> p. quietGovernance p \<longrightarrow> hasPossession p"
  shows "hasPossession person"
  using assms by blast

lemma removing_an_obstacle_to_the_exercise_of_an_existing_virtue_can_preserve_it_without_having_produced_it:
  fixes preservedByPatience producedByPatience :: "'v \<Rightarrow> bool"
    and priorHabit :: "'v"
  assumes "preservedByPatience priorHabit"
    "\<not> producedByPatience priorHabit"
  shows "\<not> (\<forall> v. preservedByPatience v \<longrightarrow> producedByPatience v)"
  using assms by blast

end
