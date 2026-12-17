theory Aquinas_SupplementMaturityAndMeasure
  imports Aquinas_SupplementFormAndReplacement
begin

lemma preserving_every_perfection_would_preserve_bodily_senescence_if_it_were_the_ground_of_honour:
  fixes elder :: "'person"
    and revered oldAfter :: "'person \<Rightarrow> bool"
  assumes "revered elder"
    "\<forall> x. revered x \<longrightarrow> oldAfter x"
  shows "\<exists> x. revered x \<and> oldAfter x"
  using assms by auto

lemma later_chronological_age_cannot_return_to_a_smaller_number_by_adding_elapsed_years:
  fixes youth past further :: "nat"
  assumes "youth < past"
  shows "past + further \<noteq> youth"
  using assms by arith

lemma prior_material_would_favour_childhood_if_antiquity_alone_ranked_the_claims_of_life_stages:
  fixes child youth :: "nat"
    and claim :: "nat \<Rightarrow> nat"
  assumes "child < youth"
    "\<forall> i j. i < j \<longrightarrow> claim j < claim i"
  shows "\<not> claim child \<le> claim youth"
  using assms(2)[rule_format, of child youth] assms(1) by arith

lemma conformity_to_christs_maturity_does_not_determine_a_persons_number_of_elapsed_years:
  fixes christ :: "'person"
    and phase :: "'person \<Rightarrow> nat"
    and mature :: "nat"
  assumes "phase christ = mature"
    "\<forall> x. phase x = phase christ"
  shows "\<forall> x. phase x = mature"
  using assms by auto

lemma a_uniquely_perfect_stage_is_selected_by_the_maximal_perfection_premise:
  fixes state :: "'person \<Rightarrow> nat"
    and mature :: "nat"
    and mostPerfect :: "nat \<Rightarrow> bool"
  assumes "\<forall> x. mostPerfect (state x)"
    "\<forall> s. mostPerfect s \<longrightarrow> s = mature"
  shows "\<forall> x. state x = mature"
  using assms by auto

lemma absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition:
  fixes remaining decline :: "nat"
  assumes "\<not> 0 < remaining"
    "\<not> 0 < decline"
  shows "remaining = 0 \<and> decline = 0"
  using assms by auto

lemma wisdom_can_sustain_the_honour_of_old_age_while_bodily_decline_ceases:
  fixes elder :: "'person"
    and wise honoured impaired :: "'person \<Rightarrow> bool"
  assumes "wise elder \<and> \<not> impaired elder"
    "\<forall> x. wise x \<longrightarrow> honoured x"
  shows "honoured elder \<and> \<not> impaired elder"
  using assms by auto

lemma equal_mature_condition_can_belong_to_persons_with_different_elapsed_lifetimes:
  fixes firstYears laterYears firstGrowth firstDecline laterGrowth laterDecline :: "nat"
  assumes "firstYears \<noteq> laterYears"
    "\<not> 0 < firstGrowth \<and> \<not> 0 < firstDecline"
    "\<not> 0 < laterGrowth \<and> \<not> 0 < laterDecline"
  shows "firstGrowth = laterGrowth \<and> firstDecline = laterDecline \<and> firstYears \<noteq> laterYears"
  using assms absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition[of firstGrowth firstDecline] absence_of_both_unfinished_growth_and_decline_determines_the_restored_condition[of laterGrowth laterDecline] by blast

lemma higher_assimilation_and_greater_attained_completion_can_run_in_opposite_orders:
  fixes child youth :: "nat"
    and assimilation completion :: "nat \<Rightarrow> nat"
  assumes "assimilation youth < assimilation child"
    "completion child < completion youth"
  shows "\<not> (\<forall> i j. assimilation i < assimilation j \<longrightarrow> completion i \<le> completion j)"
  using assms by (metis not_less)

lemma the_analogy_between_duration_and_dimension_needs_a_rule_linking_their_equalities:
  fixes first second :: "'person"
    and age heightAt :: "'person \<Rightarrow> nat"
    and measure :: "nat \<Rightarrow> nat"
  assumes "age first = age second"
    "\<forall> x. heightAt x = measure (age x)"
  shows "heightAt first = heightAt second"
  using assms by auto

lemma a_single_measure_for_each_specific_form_would_make_conspecific_statures_equal:
  fixes first second :: "'person"
    and form heightAt :: "'person \<Rightarrow> nat"
    and speciesMeasure :: "nat \<Rightarrow> nat"
  assumes "form first = form second"
    "\<forall> x. heightAt x = speciesMeasure (form x)"
  shows "heightAt first = heightAt second"
  using assms by auto

lemma a_deterministic_rule_depending_only_on_the_same_restoring_power_and_equal_receptivity_gives_one_height:
  fixes first second :: "'person"
    and power receptivity stature :: "'person \<Rightarrow> nat"
    and measuredOutcome :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "power first = power second"
    "receptivity first = receptivity second"
    "\<forall> x. stature x = measuredOutcome (power x) (receptivity x)"
  shows "stature first = stature second"
  using assms by auto

lemma preserving_each_individuals_own_attribute_precludes_uniformity_when_two_original_values_differ:
  fixes first second :: "'person"
    and due stature :: "'person \<Rightarrow> 'kind"
  assumes "due first \<noteq> due second"
    "\<forall> x. stature x = due x"
  shows "\<not> (\<forall> x. stature x = stature first)"
  using assms(1) assms(2)[rule_format, of first] assms(2)[rule_format, of second] by metis

lemma diversity_of_reward_would_imply_diversity_of_height_only_if_an_equal_height_forced_equal_reward:
  fixes first second :: "'person"
    and reward stature :: "'person \<Rightarrow> nat"
  assumes "reward first \<noteq> reward second"
    "\<forall> a b. stature a = stature b \<longrightarrow> reward a = reward b"
  shows "stature first \<noteq> stature second"
  using assms(1) assms(2)[rule_format, of first second] by blast

lemma the_species_interval_can_contain_different_individual_measures_after_restoration:
  fixes low high dueFirst dueSecond restoredFirst restoredSecond :: "nat"
  assumes "low \<le> dueFirst \<and> dueFirst \<le> high"
    "low \<le> dueSecond \<and> dueSecond \<le> high"
    "dueFirst \<noteq> dueSecond"
    "restoredFirst = dueFirst \<and> restoredSecond = dueSecond"
  shows "(low \<le> restoredFirst \<and> restoredFirst \<le> high) \<and> (low \<le> restoredSecond \<and> restoredSecond \<le> high) \<and> restoredFirst \<noteq> restoredSecond"
  using assms by auto

lemma sharing_a_completed_state_is_compatible_with_two_different_statures:
  fixes r s d e small large youthYears elderYears :: "nat"
  assumes "small \<noteq> large"
    "youthYears \<noteq> elderYears"
    "\<not> 0 < r \<and> \<not> 0 < d"
    "\<not> 0 < s \<and> \<not> 0 < e"
  shows "r = s \<and> d = e \<and> youthYears \<noteq> elderYears \<and> small \<noteq> large"
  using assms equal_mature_condition_can_belong_to_persons_with_different_elapsed_lifetimes[where firstYears=youthYears and laterYears=elderYears and firstGrowth=r and firstDecline=d and laterGrowth=s and laterDecline=e] by blast

lemma one_species_interval_cannot_force_every_pair_of_individuals_to_the_same_measure:
  fixes low high first second :: "nat"
  assumes "low \<le> first \<and> first \<le> high"
    "low \<le> second \<and> second \<le> high"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. (low \<le> x \<and> x \<le> high) \<longrightarrow> (low \<le> y \<and> y \<le> high) \<longrightarrow> x = y)"
  using assms by auto

lemma completion_at_the_proper_measure_can_add_a_deficiency_and_remove_an_excess:
  fixes short dueShort dueTall tall :: "nat"
  assumes "short \<le> dueShort"
    "dueTall \<le> tall"
  shows "short + (dueShort - short) = dueShort \<and> tall - (tall - dueTall) = dueTall"
  using assms by arith

end
