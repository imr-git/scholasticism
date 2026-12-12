theory The_Four_Wounds_And_Augustines_Two_Penal_Conditions
  imports Subtraction_By_Measure_And_Obstruction_Of_A_Standing_Capacity
begin

lemma a_cause_of_one_fault_cannot_be_its_own_effect_in_the_same_asymmetric_order:
  fixes wound act :: "'c"
    and causes :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "causes wound act"
    "\<forall> x y. causes x y \<longrightarrow> \<not> causes y x"
  shows "\<not> causes act wound"
  using assms by blast

lemma an_earlier_fault_can_produce_a_disposition_which_contributes_to_a_later_fault_without_making_the_later_fault_its_own_cause:
  fixes first wound later :: "'c"
    and before :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "before first wound \<and> before wound later"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "\<forall> x. \<not> before x x"
  shows "before first later \<and> first \<noteq> later \<and> \<not> before later first"
  using assms by blast

lemma malice_considered_as_the_earlier_fault_cannot_be_the_later_result_of_that_same_fault:
  fixes earlier malice :: "'c"
    and produces :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "malice = earlier"
    "\<forall> c. \<not> produces c c"
  shows "\<not> produces earlier malice"
  using assms by blast

lemma a_propensity_to_choose_evil_can_persist_without_a_new_deliberate_choice_of_evil_on_every_occasion:
  fixes quiet later :: "'s"
    and prone choosesWrong :: "'s \<Rightarrow> bool"
  assumes "prone quiet \<and> prone later"
    "\<not> choosesWrong quiet"
    "choosesWrong later"
  shows "(prone quiet \<and> \<not> choosesWrong quiet) \<and> (prone later \<and> choosesWrong later) \<and> \<not> (\<forall> s. prone s \<longrightarrow> choosesWrong s)"
  using assms by blast

lemma the_natural_exercise_of_the_power_of_desire_would_be_excluded_as_a_wound_if_the_name_always_denoted_that_exercise:
  fixes desire :: "'a"
    and naturalExercise wound :: "'a \<Rightarrow> bool"
  assumes "naturalExercise desire"
    "\<forall> a. naturalExercise a \<longrightarrow> \<not> wound a"
  shows "\<not> wound desire"
  using assms by blast

lemma desire_under_rational_measure_and_desire_in_excess_can_belong_to_the_same_kind_of_power_and_differ_as_to_disorder:
  fixes measured excess :: "'a"
    and desires ordered wounded :: "'a \<Rightarrow> bool"
  assumes "desires measured \<and> desires excess"
    "ordered measured \<and> \<not> ordered excess"
    "\<forall> a. desires a \<longrightarrow> (wounded a \<longleftrightarrow> \<not> ordered a)"
  shows "(desires measured \<and> \<not> wounded measured) \<and> (desires excess \<and> wounded excess)"
  using assms by blast

lemma an_unqualified_weakness_category_would_include_the_passional_cupidity_which_the_fourfold_list_gives_a_separate_place:
  fixes desire :: "'a"
    and passions broadWeak cupidity :: "'a \<Rightarrow> bool"
  assumes "passions desire \<and> cupidity desire"
    "\<forall> a. passions a \<longrightarrow> broadWeak a"
  shows "\<exists> a. cupidity a \<and> broadWeak a"
  using assms by blast

lemma weakness_by_impediment_of_reason_can_apply_to_a_desire_which_is_outside_the_strict_defect_of_fortitude:
  fixes desire :: "'a"
    and impedesReason irascible broadWeak narrowWeak :: "'a \<Rightarrow> bool"
  assumes "impedesReason desire"
    "\<forall> a. impedesReason a \<longrightarrow> broadWeak a"
    "\<not> irascible desire"
    "\<forall> a. narrowWeak a \<longrightarrow> irascible a"
  shows "(broadWeak desire \<and> \<not> narrowWeak desire) \<and> \<not> (\<forall> a. broadWeak a \<longrightarrow> narrowWeak a)"
  using assms by blast

lemma augustines_two_penal_conditions_and_their_two_consequences_do_not_supply_four_peer_faculties:
  fixes ignorance difficulty error distress :: "'d"
    and follows :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and condition consequence :: "'d \<Rightarrow> bool"
  assumes "follows error ignorance \<and> follows distress difficulty"
    "condition ignorance \<and> condition difficulty"
    "\<forall> x y. condition y \<longrightarrow> follows x y \<longrightarrow> consequence x"
  shows "(condition ignorance \<and> condition difficulty) \<and> consequence error \<and> consequence distress"
  using assms by blast

lemma three_different_appetitive_impediments_can_share_one_description_as_difficulty_while_error_and_distress_follow_as_consequences:
  fixes malice weakness cupidity :: "'w"
    and appetiteWound difficulty :: "'w \<Rightarrow> bool"
  assumes "appetiteWound malice \<and> appetiteWound weakness \<and> appetiteWound cupidity"
    "\<forall> w. appetiteWound w \<longrightarrow> difficulty w"
    "malice \<noteq> weakness"
  shows "(difficulty malice \<and> difficulty weakness \<and> difficulty cupidity) \<and> \<not> (\<forall> x y. difficulty x \<longrightarrow> difficulty y \<longrightarrow> x = y)"
  using assms by blast

lemma shared_attribution_of_the_fourfold_list_does_not_by_itself_identify_the_passage_of_bedes_commentary_that_contains_each_item:
  fixes summa commentary :: "'w"
    and attributes namesFour givesParable :: "'w \<Rightarrow> bool"
  assumes "attributes summa"
    "namesFour summa"
    "givesParable commentary"
    "\<not> namesFour commentary"
  shows "(attributes summa \<and> namesFour summa \<and> givesParable commentary) \<and> \<not> (\<forall> w. givesParable w \<longrightarrow> namesFour w)"
  using assms by blast

lemma the_loss_of_original_justice_explains_four_distinct_descriptions_through_the_four_powers_ordered_to_truth_good_difficulty_and_measured_pleasure:
  fixes person :: "'p"
    and lacksJustice losesOrder ignorance malice weakness desire :: "'p \<Rightarrow> bool"
  assumes "lacksJustice person"
    "\<forall> p. lacksJustice p \<longrightarrow> losesOrder p"
    "\<forall> p. losesOrder p \<longrightarrow> ignorance p"
    "\<forall> p. losesOrder p \<longrightarrow> malice p"
    "\<forall> p. losesOrder p \<longrightarrow> weakness p"
    "\<forall> p. losesOrder p \<longrightarrow> desire p"
  shows "lacksJustice person \<and> ignorance person \<and> malice person \<and> weakness person \<and> desire person"
proof -
 have l: "losesOrder person" using assms(1,2) by blast
 note r = four_wounds_answer_to_four_powers[where losesOrder=losesOrder and dulledReason=ignorance and perverseWill=malice and weakIrascible=weakness and unruledDesire=desire and a=person, OF l assms(3-6)]
 from r assms(1) show ?thesis by blast
qed

end
