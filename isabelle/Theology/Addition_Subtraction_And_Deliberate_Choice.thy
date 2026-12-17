theory Addition_Subtraction_And_Deliberate_Choice
  imports The_Exterior_Deed_As_Object_As_Effect_And_As_Fruit Desire_Attention_And_Ignorance The_Circumstance_That_Supplies_A_New_Moral_Object
begin

lemma symmetric_separation_between_two_grades_gives_a_reverse_transition_only_if_transitions_are_also_symmetric:
  fixes lesser greater :: "'k"
    and distance :: "'k \<Rightarrow> 'k \<Rightarrow> nat"
    and develops :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "distance lesser greater = distance greater lesser"
    "develops lesser greater"
    "\<forall> a b. develops a b \<longrightarrow> distance a b = distance b a \<longrightarrow> develops b a"
  shows "develops greater lesser"
  using assms by blast

lemma the_equal_distance_between_child_and_adult_does_not_reverse_the_order_of_development:
  fixes childAge adultAge :: "nat"
  assumes "childAge < adultAge"
  shows "childAge < adultAge \<and> \<not> adultAge < childAge"
  using assms by simp

lemma a_willingness_to_abstain_if_informed_does_not_itself_settle_the_kind_of_ignorance_in_the_present_choice:
  fixes agent :: "'p"
    and wouldAbstain recognizes abstainsNow :: "'p \<Rightarrow> bool"
  assumes "wouldAbstain agent"
    "\<forall> p. wouldAbstain p \<longrightarrow> recognizes p \<longrightarrow> abstainsNow p"
    "\<not> recognizes agent"
  shows "(recognizes agent \<longrightarrow> abstainsNow agent) \<and> \<not> recognizes agent"
  using assms by blast

lemma the_possibility_and_duty_of_learning_distinguish_the_negligent_case_from_an_ignorance_that_completely_excuses:
  fixes negligent incapable :: "'p"
    and due possible learns attributable fullExcuse :: "'p \<Rightarrow> bool"
  assumes "due negligent"
    "possible negligent"
    "\<not> learns negligent"
    "\<forall> p. due p \<longrightarrow> possible p \<longrightarrow> \<not> learns p \<longrightarrow> attributable p"
    "\<forall> p. attributable p \<longrightarrow> \<not> fullExcuse p"
    "fullExcuse incapable"
  shows "(attributable negligent \<and> \<not> fullExcuse negligent) \<and> (fullExcuse incapable \<and> incapable \<noteq> negligent)"
proof -
 note n = ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn[where occasion=negligent and due=due and possible=possible and learns=learns and attributable=attributable and unqualifiedExcuse=fullExcuse, OF assms(1-5)]
 from n assms(6) show ?thesis by metis
qed

lemma the_objection_assigns_two_moral_descriptions_to_one_material_kind_of_outward_event:
  fixes judicial wrongful :: "'a"
    and material :: "'a \<Rightarrow> 'k"
    and just :: "'a \<Rightarrow> bool"
  assumes "material judicial = material wrongful"
    "just judicial \<and> \<not> just wrongful"
  shows "(material judicial = material wrongful \<and> judicial \<noteq> wrongful) \<and> \<not> (\<forall> a b. material a = material b \<longrightarrow> (just a \<longleftrightarrow> just b))"
  using assms by metis

lemma a_good_end_cannot_make_intrinsically_wrong_means_right_and_a_shared_outward_description_does_not_settle_the_specific_wrong:
  fixes theft judicial :: "'a"
    and worthy permitted right wrongByObject sameOutward :: "'a \<Rightarrow> bool"
  assumes "worthy theft"
    "\<not> permitted theft"
    "\<forall> a. right a \<longrightarrow> permitted a \<and> worthy a"
    "sameOutward judicial"
    "\<not> wrongByObject judicial"
  shows "(worthy theft \<and> \<not> right theft) \<and> (sameOutward judicial \<and> \<not> wrongByObject judicial) \<and> \<not> (\<forall> a. worthy a \<longrightarrow> right a)"
proof -
 note n = augustines_case_of_theft_for_alms_preserves_the_difference_between_a_good_end_and_permissible_means[where theft=theft and worthy=worthy and permitted=permitted and right=right, OF assms(1-3)]
 from n assms(1,4,5) show ?thesis by blast
qed

lemma one_and_the_same_debt_cannot_be_classified_as_both_eternal_and_temporal_in_the_same_respect:
  fixes d :: "'d"
    and temporal enduring lightDebt :: "'d \<Rightarrow> bool"
  assumes "enduring d"
    "\<forall> x. enduring x \<longrightarrow> \<not> temporal x"
    "\<forall> x. lightDebt x \<longrightarrow> temporal x"
  shows "\<not> lightDebt d"
  using assms by blast

lemma adding_a_lesser_wrong_keeps_an_existing_grave_object_while_lack_of_deliberation_can_limit_imputation_of_a_different_instance:
  fixes deliberateCase suddenCase :: "'a"
    and graveKind deliberate fullyMortal lesserAdded originalDisorder :: "'a \<Rightarrow> bool"
  assumes "originalDisorder deliberateCase \<and> lesserAdded deliberateCase"
    "\<forall> a. originalDisorder a \<longrightarrow> lesserAdded a \<longrightarrow> graveKind a"
    "graveKind suddenCase"
    "\<not> deliberate suddenCase"
    "\<forall> a. fullyMortal a \<longrightarrow> deliberate a"
  shows "(graveKind deliberateCase \<and> originalDisorder deliberateCase) \<and> (graveKind suddenCase \<and> \<not> fullyMortal suddenCase) \<and> \<not> (\<forall> a. graveKind a \<longrightarrow> fullyMortal a)"
proof -
 note n = lack_of_deliberation_prevents_full_mortal_imputation[where graveKind=graveKind and deliberate=deliberate and fullyMortal=fullyMortal and a=suddenCase, OF assms(3-5)]
 from n assms(1,2) show ?thesis by blast
qed

end
