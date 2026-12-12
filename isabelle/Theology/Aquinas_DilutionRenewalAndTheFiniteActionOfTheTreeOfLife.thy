theory Aquinas_DilutionRenewalAndTheFiniteActionOfTheTreeOfLife
  imports Aquinas_TheTwoCommandsInTheGardenAndTheMealOfTheRisenChrist
begin

lemma a_food_that_is_itself_consumed_can_prevent_dissolution_for_a_time_without_conferring_an_inexhaustible_power:
  fixes duration :: "nat"
    and actsAt :: "nat \<Rightarrow> bool"
  assumes "0 < duration"
    "\<forall> n. actsAt n \<longleftrightarrow> n < duration"
  shows "actsAt 0 \<and> \<not> actsAt duration \<and> \<not> (\<forall> n. actsAt n)"
  using assms by (metis less_irrefl)

lemma natural_replenishment_or_strengthening_need_not_make_up_the_whole_cause_of_enduring_life:
  fixes garden :: "'course"
    and eats strengthened confirmed :: "'course \<Rightarrow> bool"
  assumes "eats garden"
    "\<forall> c. eats c \<longrightarrow> strengthened c"
    "\<not> confirmed garden"
  shows "(strengthened garden \<and> \<not> confirmed garden) \<and> \<not> (\<forall> c. strengthened c \<longrightarrow> confirmed c)"
  using assms by blast

lemma neither_of_aristotles_two_purposes_of_ambrosia_proves_that_eating_causes_intrinsic_eternity:
  fixes nectar :: "'meal"
    and pleasureOnly sustains explains independent :: "'meal \<Rightarrow> bool"
  assumes "pleasureOnly nectar \<or> sustains nectar"
    "\<forall> m. pleasureOnly m \<longrightarrow> \<not> explains m"
    "\<forall> m. sustains m \<longrightarrow> \<not> independent m"
  shows "\<not> (explains nectar \<and> independent nectar)"
  using assms by blast

lemma the_exclusion_from_the_tree_in_genesis_supplies_a_means_end_connection_without_implying_irrevocability_after_one_meal:
  fixes barred permitted :: "'course"
    and access eats continued :: "'course \<Rightarrow> bool"
  assumes "\<not> access barred \<and> access permitted"
    "eats permitted"
    "\<forall> c. eats c \<longrightarrow> continued c"
    "\<forall> c. eats c \<longrightarrow> access c"
  shows "(\<not> eats barred \<and> eats permitted \<and> continued permitted) \<and> barred \<noteq> permitted"
  using assms by blast

lemma ambrosiasters_counterfactual_access_after_the_fall_does_not_assert_that_the_expelled_adam_ate:
  fixes expelled allowed :: "'course"
    and fallen eats preserved :: "'course \<Rightarrow> bool"
  assumes "fallen expelled \<and> fallen allowed"
    "\<not> eats expelled \<and> eats allowed"
    "\<forall> c. eats c \<longrightarrow> preserved c"
  shows "(fallen allowed \<and> preserved allowed) \<and> (fallen expelled \<and> \<not> eats expelled) \<and> allowed \<noteq> expelled"
  using assms by blast

lemma replacing_what_is_lost_and_restoring_the_power_to_assimilate_are_two_different_remedies:
  fixes loss young mature aged :: "nat"
  assumes "loss < young \<and> mature = loss \<and> aged < loss"
  shows "(0 < young - loss \<and> mature - loss = 0) \<and> (0 < loss - aged \<and> aged < young) \<and> young \<noteq> mature"
  using assms by arith

lemma a_fixed_quantity_of_wine_in_successively_larger_mixtures_gives_a_decreasing_share_at_each_addition_of_water:
  fixes water added :: "nat"
  assumes "0 < added"
  shows "1 * (1 + water) < 1 * (1 + water + added) \<and> 1 + water \<noteq> 1 + water + added"
  using assms by simp

lemma when_one_finite_eating_has_expired_continuing_animal_life_requires_renewal_if_translation_has_not_occurred:
  fixes first second :: "'interval"
    and expires persists renewed translated :: "'interval \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "expires first \<and> expires second"
    "persists first \<and> persists second"
    "\<forall> t. expires t \<longrightarrow> persists t \<longrightarrow> renewed t \<or> translated t"
    "\<not> translated first \<and> \<not> translated second"
  shows "(renewed first \<and> renewed second) \<and> (\<exists> x y. x \<noteq> y \<and> renewed x \<and> renewed y)"
  using finite_preservation_by_the_tree_calls_for_renewal_or_translation[where interval=first and expires=expires and persists=persists and renewed=renewed and translated=translated] finite_preservation_by_the_tree_calls_for_renewal_or_translation[where interval=second and expires=expires and persists=persists and renewed=renewed and translated=translated] assms by blast

lemma bedes_commanded_final_eating_supplies_a_transition_that_an_ordinary_renewal_does_not_supply_in_the_summa:
  fixes initial completed :: "'stage"
    and nourished maintained canDie confirmed needsFood commanded :: "'stage \<Rightarrow> bool"
  assumes "nourished initial"
    "\<forall> t. nourished t \<longrightarrow> maintained t"
    "canDie initial"
    "\<forall> t. confirmed t \<longrightarrow> \<not> canDie t"
    "needsFood initial"
    "commanded completed"
    "\<forall> t. commanded t \<longrightarrow> confirmed t"
    "\<forall> t. confirmed t \<longrightarrow> \<not> needsFood t"
  shows "(maintained initial \<and> \<not> confirmed initial) \<and> (confirmed completed \<and> \<not> needsFood completed) \<and> initial \<noteq> completed"
  using the_commanded_final_eating_in_bedes_account_marks_a_transition_which_ordinary_food_does_not_produce[where initial=initial and completed=completed and nourished=nourished and maintained=maintained and canDie=canDie and confirmed=confirmed and needsFood=needsFood and commandedEating=commanded, OF assms] by blast

lemma the_objections_and_the_two_contraries_converge_when_absolute_incorruptibility_is_distinguished_from_a_finite_barrier_to_corruption:
  fixes first :: "'course"
    and ate repeated finalCondition finiteAid :: "'course \<Rightarrow> bool"
  assumes "ate first"
    "\<not> repeated first"
    "\<forall> c. finalCondition c \<longrightarrow> repeated c"
    "\<forall> c. ate c \<longrightarrow> finiteAid c"
  shows "(ate first \<and> finiteAid first \<and> \<not> finalCondition first) \<and> \<not> (\<forall> c. ate c \<longrightarrow> finalCondition c)"
  using one_eating_of_the_tree_need_not_confer_the_effect_assigned_to_repeated_eating[where garden=first and ate=ate and repeated=repeated and secured=finalCondition, OF assms(1,2,3)] assms by blast

end
