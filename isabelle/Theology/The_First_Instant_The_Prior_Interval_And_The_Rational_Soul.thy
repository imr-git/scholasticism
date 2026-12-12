theory The_First_Instant_The_Prior_Interval_And_The_Rational_Soul
  imports Natural_Filiation_Adoption_And_The_Preparation_Of_Matter
begin

lemma the_temple_figure_yields_a_duration_for_first_formation_only_if_perfection_means_first_formation_alone:
  fixes duration :: "'e \<Rightarrow> nat"
    and growthToMeasure formed :: "'e"
  assumes "duration growthToMeasure = 46"
    "growthToMeasure = formed"
  shows "duration formed = 46"
  using assms by auto

lemma a_positive_duration_of_growth_need_not_be_a_positive_duration_of_the_initial_formation:
  fixes formation growth total :: "nat"
  assumes "formation = 0"
    "0 < growth"
    "total = formation + growth"
  shows "0 < total \<and> total \<noteq> formation"
  using assms by arith

lemma if_every_prior_local_motion_were_part_of_formation_its_duration_would_be_a_lower_bound_for_formation:
  fixes travel formation :: "nat"
  assumes "0 < travel"
    "travel \<le> formation"
  shows "0 < formation"
  using assms by arith

lemma the_end_of_preparatory_motion_can_coincide_with_a_change_at_the_boundary_of_the_interval:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and start terminus formation :: "'t"
  assumes "before start terminus"
    "formation = terminus"
  shows "before start formation \<and> formation = terminus"
  using assms by auto

lemma two_distinct_ordered_instants_in_a_dense_time_would_leave_an_instant_between_them:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and lastEarlier firstLater :: "'t"
  assumes "before lastEarlier firstLater"
    "\<forall> a b. before a b \<longrightarrow> (\<exists> c. before a c \<and> before c b)"
  shows "\<exists> c. before lastEarlier c \<and> before c firstLater"
  using assms by blast

lemma the_open_interval_before_formation_has_no_greatest_instant_even_when_the_formed_state_has_a_first_boundary:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and formed :: "'t \<Rightarrow> bool"
    and boundary :: "'t"
  assumes "\<forall> x y. before x y \<longrightarrow> (\<exists> z. before x z \<and> before z y)"
    "formed boundary"
    "\<forall> x. before x boundary \<longrightarrow> \<not> formed x"
  shows "(formed boundary \<and> (\<forall> x. before x boundary \<longrightarrow> \<not> formed x)) \<and> \<not> (\<exists> last. before last boundary \<and> (\<forall> z. before z boundary \<longrightarrow> \<not> before last z))"
  using assms by blast

lemma a_temporal_measure_for_growth_transfers_to_first_formation_only_if_both_proceed_by_the_same_kind_of_agency:
  fixes naturalOperation successive :: "'e \<Rightarrow> bool"
    and growth formation :: "'e"
  assumes "naturalOperation growth \<and> naturalOperation formation"
    "successive growth"
    "\<forall> a b. naturalOperation a \<longrightarrow> naturalOperation b \<longrightarrow> successive a \<longrightarrow> successive b"
  shows "successive formation"
  using assms by blast

lemma the_usual_growth_of_the_formed_body_and_the_extraordinary_initial_formation_can_have_different_temporal_profiles:
  fixes naturalGrowth divineFormation successive :: "'e \<Rightarrow> bool"
    and growth formation :: "'e"
  assumes "naturalGrowth growth \<and> divineFormation formation"
    "\<forall> e. naturalGrowth e \<longrightarrow> successive e"
    "\<not> successive formation"
  shows "(successive growth \<and> \<not> successive formation) \<and> divineFormation formation"
  using assms by blast

lemma gregorys_immediate_word_in_the_womb_and_word_made_flesh_locate_both_claims_at_that_moment:
  fixes present incarnate :: "'t \<Rightarrow> bool"
    and beginning :: "'t"
  assumes "present beginning \<and> incarnate beginning"
  shows "\<exists> t. present t \<and> incarnate t"
  using assms by blast

lemma the_objection_from_leos_shared_principle_requires_the_same_elapsed_time_as_well_as_the_same_requirement_for_animation:
  fixes timeToAnimation :: "'b \<Rightarrow> nat"
    and christ ordinary :: "'b"
  assumes "0 < timeToAnimation ordinary"
    "timeToAnimation christ = timeToAnimation ordinary"
  shows "0 < timeToAnimation christ"
  using assms by auto

lemma one_rule_for_animation_at_disposition_is_consistent_with_arriving_at_that_disposition_at_different_times:
  fixes disposedAt animatedAt :: "'b \<Rightarrow> 't"
    and christ other :: "'b"
  assumes "\<forall> b. animatedAt b = disposedAt b"
    "disposedAt christ \<noteq> disposedAt other"
  shows "animatedAt christ \<noteq> animatedAt other"
  using assms by metis

lemma the_objection_from_size_requires_one_fixed_threshold_for_every_body_capable_of_animation:
  fixes size :: "'b \<Rightarrow> nat"
    and animated :: "'b \<Rightarrow> bool"
    and early :: "'b"
    and threshold :: "nat"
  assumes "size early < threshold"
    "\<forall> b. animated b \<longrightarrow> threshold \<le> size b"
  shows "\<not> animated early"
  using assms by fastforce

lemma a_range_of_suitable_sizes_can_contain_an_earlier_smaller_size_and_a_later_larger_one:
  fixes lower earlier later upper :: "nat"
  assumes "lower \<le> earlier"
    "earlier < later"
    "later \<le> upper"
  shows "(lower \<le> earlier \<and> earlier \<le> upper) \<and> (lower \<le> later \<and> later \<le> upper) \<and> earlier \<noteq> later"
  using assms by arith

lemma a_succession_of_imperfect_and_perfect_forms_requires_more_than_one_time_only_if_the_order_is_temporal:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and living animal human :: "'t"
  assumes "before living animal"
    "before animal human"
    "\<forall> a b c. before a b \<longrightarrow> before b c \<longrightarrow> before a c"
    "\<forall> t. \<not> before t t"
  shows "living \<noteq> human"
  using assms by metis

lemma a_sequence_in_ordinary_preparation_does_not_exclude_an_initial_perfect_disposition_at_the_extraordinary_conception:
  fixes disposed animated :: "'t \<Rightarrow> bool"
    and first :: "'t"
  assumes "disposed first"
    "\<forall> t. disposed t \<longrightarrow> animated t"
  shows "(disposed first \<and> animated first) \<and> \<not> (\<forall> t. disposed t \<longrightarrow> \<not> animated t)"
  using assms by blast

lemma damascenes_three_simultaneous_descriptions_exclude_a_stage_of_animated_flesh_not_yet_belonging_to_the_word:
  fixes beginning :: "'t"
    and flesh animated assumed :: "'t \<Rightarrow> bool"
  assumes "flesh beginning"
    "\<forall> t. flesh t \<longrightarrow> animated t"
    "\<forall> t. flesh t \<longrightarrow> assumed t"
  shows "(flesh beginning \<and> animated beginning \<and> assumed beginning) \<and> \<not> (\<exists> t. flesh t \<and> animated t \<and> \<not> assumed t)"
proof -
  have prior: "(animated beginning \<and> assumed beginning) \<and> \<not> (\<exists>t. flesh t \<and> animated t \<and> \<not> assumed t)" by (rule simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage[where conception=beginning and humanFlesh=flesh and animated=animated and assumed=assumed, OF assms])
  from assms(1) prior show ?thesis by blast
qed

end
