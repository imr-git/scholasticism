theory The_Known_Fruit_The_Missed_Office_And_The_Freedom_To_Abstain
  imports The_Fruit_Of_A_Field_And_The_Taste_Of_Medicine Omission_Voluntary_Control_And_The_Two_Rules_Of_Action
begin

lemma the_tree_can_be_known_from_fruit_without_a_continuous_display_of_its_disposition:
  fixes sound :: "'p \<Rightarrow> bool" and good :: "'a \<Rightarrow> bool" and acts :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes obs: "acts active deed \<and> good deed" and sign: "\<forall> p a. \<not> sound p \<longrightarrow> acts p a \<longrightarrow> \<not> good a"
    and vice: "\<not> sound resting" and inactive: "\<forall> a. \<not> acts resting a"
  shows "sound active \<and> (\<not> sound resting \<and> \<not> (\<exists> a. acts resting a)) \<and>
    \<not> (\<forall> p. \<not> sound p \<longrightarrow> (\<exists> a. acts p a))"
  using judging_the_tree_from_its_fruit_requires_a_sign_that_discriminates[where
    goodTree=sound and goodFruit=good and bears=acts and tree=active and sample=deed]
    obs sign vice inactive by blast

lemma many_on_the_broad_way_does_not_by_itself_settle_a_majority:
  shows "\<forall> threshold :: nat. \<exists> (broad :: nat) (narrow :: nat). threshold \<le> broad \<and> 1 < broad \<and> broad < narrow"
  proof
    fix threshold :: nat
    show "\<exists> (broad :: nat) (narrow :: nat). threshold \<le> broad \<and> 1 < broad \<and> broad < narrow"
      by (rule exI[where x="threshold+2"], rule exI[where x="threshold+3"], simp)
  qed

lemma the_habit_can_last_longer_because_an_operation_ceases_without_implying_a_difference_of_kind:
  fixes habit act :: "'t \<Rightarrow> bool"
  assumes "habit earlier \<and> act earlier" "habit later \<and> \<not> act later"
  shows "(\<exists> t. habit t \<and> act t) \<and> (\<exists> t. habit t \<and> \<not> act t) \<and> earlier \<noteq> later \<and> \<not> (\<forall> t. habit t \<longrightarrow> act t)"
  using assms by blast

lemma external_force_and_free_nonuse_give_different_exceptions_to_regular_operation:
  fixes power hindered operates :: "'a \<Rightarrow> bool"
  assumes "power stone \<longrightarrow> \<not> hindered stone \<longrightarrow> operates stone"
    "power stone \<and> \<not> operates stone \<and> power person \<and> \<not> hindered person \<and> \<not> operates person"
  shows "hindered stone \<and> (power person \<and> \<not> hindered person \<and> \<not> operates person) \<and>
    \<not> (\<forall> x. power x \<longrightarrow> \<not> hindered x \<longrightarrow> operates x)" using assms by blast

lemma the_choice_of_a_late_vigil_can_explain_the_missed_office_without_being_its_object:
  fixes chose intendsOmission missed :: "'e \<Rightarrow> bool" and beforeEvent causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "beforeEvent vigil office" "\<forall> x. \<not> beforeEvent x x"
    "chose vigil \<and> causes vigil office \<and> missed office \<and> \<not> intendsOmission vigil"
  shows "vigil \<noteq> office \<and> (\<exists> x. chose x \<and> causes x office \<and> \<not> intendsOmission x) \<and>
    \<not> (\<forall> x. chose x \<longrightarrow> causes x office \<longrightarrow> missed office \<longrightarrow> intendsOmission x)" using assms by blast

lemma augustines_longer_formula_explicitly_requires_freedom_to_abstain:
  fixes wills forbidden canAbstain :: "'a \<Rightarrow> bool"
  shows "(\<forall> a. (wills a \<and> forbidden a) \<longleftrightarrow> ((wills a \<and> forbidden a) \<and> canAbstain a)) \<longleftrightarrow>
    (\<forall> a. wills a \<longrightarrow> forbidden a \<longrightarrow> canAbstain a)" by blast

lemma comparing_travelers_on_two_ways_leaves_the_reference_population_to_be_fixed:
  shows "(\<forall> (broad :: nat) (narrow :: nat). narrow < broad \<longrightarrow> broad + narrow < 2 * broad) \<and>
    (\<exists> (broad :: nat) (narrow :: nat) (other :: nat). narrow < broad \<and> 1 < broad \<and>
      \<not> (broad + narrow + other < 2 * broad))"
  apply (rule conjI)
   apply simp
  by (rule exI[where x=7], rule exI[where x=2], rule exI[where x=12], simp)

end
