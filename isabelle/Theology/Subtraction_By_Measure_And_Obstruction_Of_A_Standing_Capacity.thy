theory Subtraction_By_Measure_And_Obstruction_Of_A_Standing_Capacity
  imports The_Wounded_Traveller_And_Three_Senses_Of_Natural_Good
begin

lemma a_finite_store_can_be_exhausted_by_equal_units_while_the_denominator_of_the_dyadic_remainder_grows_at_every_finite_step:
  fixes stock steps :: nat
  shows "stock - stock = 0 \<and> (0 < (2::nat)^steps \<and> (2::nat)^steps < 2^(steps+1))"
  by simp

lemma one_more_obstacle_can_always_be_added_without_spending_one_more_unit_of_the_rational_capacity_it_obstructs:
  fixes n :: "nat"
    and rootRemains :: "nat \<Rightarrow> bool"
  assumes "rootRemains 0"
    "\<forall> k. rootRemains k \<longrightarrow> rootRemains (k + 1)"
  shows "rootRemains n \<and> (\<exists> later. n < later \<and> rootRemains later)"
proof -
 have all: "\<And>k. rootRemains k" proof -
  fix k show "rootRemains k" by (induction k) (use assms in auto)
 qed
 have "n < n+1 \<and> rootRemains (n+1)" using all by simp
 with all show ?thesis by blast
qed

lemma the_homogeneous_parts_objection_requires_all_remaining_parts_to_be_removable_in_the_same_sense:
  fixes parcel :: "'b"
    and part :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and removable :: "'b \<Rightarrow> bool"
    and removedTogether :: "'b \<Rightarrow> bool"
  assumes "\<forall> p. part p parcel \<longrightarrow> removable p"
    "(\<forall> p. part p parcel \<longrightarrow> removable p) \<longrightarrow> removedTogether parcel"
  shows "removedTogether parcel"
  using assms by blast

lemma one_natural_inclination_can_retain_its_rational_foundation_and_be_less_able_to_reach_its_end:
  fixes inclination :: "'i"
    and rooted impeded diminishedAtEnd destroyedAtRoot :: "'i \<Rightarrow> bool"
  assumes "rooted inclination"
    "impeded inclination"
    "\<forall> i. impeded i \<longrightarrow> diminishedAtEnd i"
    "\<forall> i. rooted i \<longrightarrow> \<not> destroyedAtRoot i"
  shows "(diminishedAtEnd inclination \<and> \<not> destroyedAtRoot inclination) \<and> \<not> (\<forall> i. diminishedAtEnd i \<longrightarrow> destroyedAtRoot i)"
  using assms by blast

lemma inference_from_an_absent_exercise_to_an_absent_capacity_requires_a_power_to_be_reducible_to_act_under_present_conditions:
  fixes person :: "'p"
    and canBeRestored hasRoot :: "'p \<Rightarrow> bool"
  assumes "\<not> canBeRestored person"
    "\<forall> p. hasRoot p \<longrightarrow> canBeRestored p"
  shows "\<not> hasRoot person"
  using assms by blast

lemma the_analogy_of_remorse_and_of_the_blind_subject_distinguishes_a_radical_aptitude_from_the_conditions_for_its_exercise:
  fixes judged blind :: "'p"
    and remorse retainsRoot grace restored speciesSight organ sees :: "'p \<Rightarrow> bool"
  assumes "remorse judged"
    "\<forall> p. remorse p \<longrightarrow> retainsRoot p"
    "\<forall> p. restored p \<longrightarrow> grace p"
    "\<not> grace judged"
    "speciesSight blind"
    "\<not> organ blind"
    "\<forall> p. sees p \<longrightarrow> organ p"
  shows "(retainsRoot judged \<and> \<not> restored judged) \<and> (speciesSight blind \<and> \<not> sees blind)"
  using assms by blast

lemma if_a_fault_can_inhere_only_in_a_good_and_cannot_inhere_in_opposed_virtue_or_grace_its_remaining_subject_must_be_a_natural_good:
  fixes bears good natural virtue grace :: "'g \<Rightarrow> bool"
  assumes "\<exists> g. good g \<and> bears g"
    "\<forall> g. good g \<longrightarrow> natural g \<or> virtue g \<or> grace g"
    "\<forall> g. bears g \<longrightarrow> \<not> virtue g \<and> \<not> grace g"
  shows "\<exists> g. natural g \<and> bears g"
  using assms by blast

lemma an_agent_capable_of_fault_still_has_the_rational_root_of_virtue_even_when_a_later_graver_fault_adds_a_greater_impediment:
  fixes person :: "'p"
    and capable rational root impeded :: "'p \<Rightarrow> bool"
    and earlier later :: "nat"
  assumes "capable person"
    "\<forall> p. capable p \<longrightarrow> rational p"
    "impeded person"
    "\<forall> p. rational p \<longrightarrow> root p"
    "earlier < later"
  shows "(impeded person \<and> root person) \<and> earlier < later \<and> \<not> later \<le> earlier"
proof -
 have r: "rational person" using assms(1,2) by blast
 note h = impediments_leave_the_natural_root_of_virtue[where rational=rational and retainsRoot=root and impeded=impeded and a=person, OF r assms(3,4)]
 from h assms(5) show ?thesis by auto
qed

end
