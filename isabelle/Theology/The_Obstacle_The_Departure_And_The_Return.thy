theory The_Obstacle_The_Departure_And_The_Return
  imports The_Stain_Of_An_Act_And_The_Object_Of_Love
begin

lemma excluding_habits_and_dispositions_excludes_every_surviving_effect_only_under_an_exhaustive_classification_of_what_can_remain:
  fixes stain :: "'e"
    and remains habit disposition :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. remains e \<longrightarrow> habit e \<or> disposition e"
    "\<not> habit stain \<and> \<not> disposition stain"
  shows "\<not> remains stain"
  using assms by blast

lemma the_exhaustion_of_positive_remainders_by_habit_and_disposition_is_compatible_with_a_remaining_privation_of_union:
  fixes privation :: "'e"
    and remains positive habit disposition :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. remains e \<longrightarrow> positive e \<longrightarrow> habit e \<or> disposition e"
    "remains privation"
    "\<not> habit privation \<and> \<not> disposition privation"
  shows "(remains privation \<and> \<not> positive privation) \<and> \<not> (\<forall> e. remains e \<longrightarrow> habit e \<or> disposition e)"
  using assms by blast

lemma the_shadow_analogy_would_eliminate_the_stain_if_cessation_preserved_all_other_relations_to_the_source_of_light:
  fixes later :: "'t"
    and obstacle shadow unchanged :: "'t \<Rightarrow> bool"
  assumes "\<not> obstacle later"
    "unchanged later"
    "\<forall> t. unchanged t \<longrightarrow> shadow t \<longrightarrow> obstacle t"
  shows "\<not> shadow later"
  using assms by blast

lemma removing_an_obstacle_from_a_fixed_medium_and_ceasing_an_act_after_departure_leave_different_conditions_for_illumination:
  fixes medium agent :: "'c"
    and blocked aligned lit :: "'c \<Rightarrow> bool"
  assumes "\<not> blocked medium \<and> \<not> blocked agent"
    "aligned medium \<and> \<not> aligned agent"
    "\<forall> c. aligned c \<longrightarrow> \<not> blocked c \<longrightarrow> lit c"
    "\<forall> c. lit c \<longrightarrow> aligned c"
  shows "(lit medium \<and> \<not> lit agent) \<and> \<not> (\<forall> c. \<not> blocked c \<longrightarrow> lit c)"
  using assms by blast

lemma dependence_on_an_earlier_act_implies_simultaneous_cessation_only_if_the_effect_needs_the_act_to_be_current:
  fixes later :: "'t"
    and moving distant :: "'t \<Rightarrow> bool"
  assumes "\<not> moving later"
    "\<forall> t. distant t \<longrightarrow> moving t"
  shows "\<not> distant later"
  using assms by blast

lemma a_journey_that_has_ended_can_have_produced_the_distance_that_still_explains_the_absence_of_light:
  fixes departure rest :: "'t"
    and moved separated lack :: "'t \<Rightarrow> bool"
  assumes "moved departure"
    "\<forall> t. moved t \<longrightarrow> separated rest"
    "\<not> moved rest"
    "\<forall> t. separated t \<longrightarrow> lack t"
  shows "(separated rest \<and> lack rest \<and> \<not> moved rest) \<and> \<not> (\<forall> t. lack t \<longrightarrow> moved t)"
  using assms by blast

lemma the_delegations_appeal_to_a_lasting_peor_stain_can_survive_their_acceptance_that_the_new_altar_is_a_witness:
  fixes Peor altar :: "'e"
    and earlierFault continuing erectedForWitness rivalSacrifice :: "'e \<Rightarrow> bool"
  assumes "earlierFault Peor \<and> continuing Peor"
    "erectedForWitness altar"
    "\<forall> e. erectedForWitness e \<longrightarrow> \<not> rivalSacrifice e"
  shows "(earlierFault Peor \<and> continuing Peor \<and> \<not> rivalSacrifice altar) \<and> \<not> (\<forall> e. continuing e \<longrightarrow> rivalSacrifice altar)"
  using assms by blast

lemma the_orientation_left_by_cessation_preserves_the_stain_until_a_return_to_the_light_restores_the_prior_relation:
  fixes stained :: "orientation \<Rightarrow> bool"
  assumes "stained Away" "\<not> stained Toward"
  shows "stained (after_change (after_change Toward Depart) Cease) \<and> \<not> stained (after_change (after_change Toward Depart) ReturnToGood)"
proof -
 from cessation_and_return_differ have l: "after_change (after_change Toward Depart) Cease = Away" and r: "after_change (after_change Toward Depart) ReturnToGood = Toward" by blast+
 show ?thesis unfolding l r using assms by blast
qed

end
