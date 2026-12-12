theory Aquinas_SupplementAffinityAndHistoricalCauses
  imports Aquinas_SupplementKinshipLawAndTime
begin

lemma denying_the_name_affinity_of_the_spouses_defeats_an_indirect_relation_only_if_every_cause_bears_the_name_of_its_effect:
  fixes wife husband relative :: "'e"
    and affinal :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> affinal wife husband"
      "(\<forall> x. affinal wife x \<longrightarrow> affinal wife husband)"
  shows "\<not> affinal wife relative"
  using assms by blast

lemma numerical_distinction_of_two_relatives_excludes_a_derived_union_only_if_their_shared_root_is_disregarded:
  fixes husband relative wife :: "'e"
    and relatedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "husband \<noteq> relative"
      "(\<forall> x y. x \<noteq> y \<longrightarrow> relatedTo wife x \<longrightarrow> \<not> relatedTo wife y)"
      "relatedTo wife husband"
  shows "\<not> relatedTo wife relative"
  using assms by blast

lemma lack_of_a_new_event_in_a_relative_blocks_an_affinal_relation_only_if_all_real_relations_require_a_concurrent_event_in_each_endpoint:
  fixes relative :: "'e"
    and changedNow acquiresAffinity :: "'e \<Rightarrow> bool"
  assumes "\<not> changedNow relative"
      "(\<forall> x. acquiresAffinity x \<longrightarrow> changedNow x)"
  shows "\<not> acquiresAffinity relative"
  using assms by blast

lemma the_one_flesh_argument_transfers_the_husbands_tie_to_a_relative_under_an_explicit_rule_of_derived_relatedness:
  fixes wife husband relative :: "'e"
    and maritalUnion bloodKin derivedKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "maritalUnion wife husband"
      "bloodKin husband relative"
      "(\<forall> x y z. maritalUnion x y \<longrightarrow> bloodKin y z \<longrightarrow> derivedKin x z)"
  shows "derivedKin wife relative"
  using assms by blast

lemma the_authorities_collected_by_lombard_apply_the_same_degree_to_the_spouses_sister_as_to_a_sibling:
  fixes spouse sister :: "'e"
    and bloodDegree affineDegree :: "'e \<Rightarrow> 'e \<Rightarrow> nat"
  assumes "bloodDegree spouse sister = 1"
      "(\<forall> x y. affineDegree x y = bloodDegree x y)"
  shows "affineDegree spouse sister = 1"
  using assms by simp

lemma a_distinct_marital_relation_can_cause_an_affinal_relation_without_being_named_affinity:
  fixes marriage affinity :: "'e"
    and name :: "'e \<Rightarrow> nat"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes marriage affinity"
      "name marriage \<noteq> name affinity"
  shows "\<not> ((\<forall> x y. causes x y \<longrightarrow> name x = name y))"
  using assms by blast

lemma the_common_root_and_distinct_persons_allow_a_derived_relation_with_a_different_kind_of_link:
  fixes wife husband relative :: "'e"
    and sharesRoot joinedDirectly affinal :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sharesRoot husband relative \<and> husband \<noteq> relative"
      "joinedDirectly wife husband"
      "(\<forall> x y z. joinedDirectly x y \<longrightarrow> sharesRoot y z \<longrightarrow> y \<noteq> z \<longrightarrow> affinal x z)"
  shows "affinal wife relative \<and> husband \<noteq> relative"
  using assms by blast

lemma a_later_equality_can_arise_through_one_subjects_change_against_a_quantity_the_other_already_had:
  fixes firstBefore secondBefore firstAfter secondAfter :: nat
  assumes "firstBefore < secondBefore" "secondAfter = secondBefore" "firstAfter = secondBefore"
  shows "firstBefore \<noteq> secondBefore \<and> firstAfter = secondAfter \<and> firstBefore < firstAfter"
  using assms by arith

lemma the_death_of_a_spouse_ends_affinity_only_under_the_assumption_that_present_marriage_is_its_continuing_cause:
  fixes laterTime :: "'e"
    and marriageContinues affineTie :: "'e \<Rightarrow> bool"
  assumes "\<not> marriageContinues laterTime"
      "(\<forall> t. affineTie t \<longrightarrow> marriageContinues t)"
  shows "\<not> affineTie laterTime"
  using assms by blast

lemma the_disappearance_of_the_dead_intermediarys_present_relation_would_end_the_survivors_tie_only_if_it_were_the_necessary_proximate_cause:
  fixes time :: "'e"
    and intermediarysCurrentKinship survivorsAffinity :: "'e \<Rightarrow> bool"
  assumes "\<not> intermediarysCurrentKinship time"
      "(\<forall> t. survivorsAffinity t \<longrightarrow> intermediarysCurrentKinship t)"
  shows "\<not> survivorsAffinity time"
  using assms by blast

lemma an_enduring_tie_between_living_endpoints_can_survive_the_death_of_the_intermediary:
  fixes wife relative intermediate :: "'e"
    and alive :: "'e \<Rightarrow> bool"
    and historicTie remains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "alive wife \<and> alive relative"
      "\<not> alive intermediate"
      "historicTie wife relative"
      "(\<forall> x y. historicTie x y \<longrightarrow> alive x \<longrightarrow> alive y \<longrightarrow> remains x y)"
  shows "remains wife relative \<and> \<not> alive intermediate"
  using assms by blast

definition remains_affinal_by_past_union :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "remains_affinal_by_past_union event now firstAlive secondAlive \<longleftrightarrow> event \<le> now \<and> firstAlive \<and> secondAlive"
lemma a_preceding_union_remains_a_past_event_at_every_later_date_while_life_is_required_only_of_the_two_affines:
  assumes "event \<le> date" "date \<le> later"
  shows "remains_affinal_by_past_union event later True True \<and>
    \<not> remains_affinal_by_past_union event later False True \<and>
    \<not> remains_affinal_by_past_union event later True False"
  using assms unfolding remains_affinal_by_past_union_def by auto

lemma a_union_completed_before_a_death_remains_earlier_than_any_subsequent_time:
  fixes dateOfUnion dateOfDeath later :: "nat"
  assumes "dateOfUnion < dateOfDeath"
      "dateOfDeath \<le> later"
  shows "dateOfUnion < later"
  using assms by arith

lemma a_prior_union_with_a_then_living_relative_is_an_available_intermediate_witness_after_death:
  fixes wife intermediate relative :: "'e"
    and onceUnited onceKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and alive :: "'e \<Rightarrow> bool"
  assumes "onceUnited wife intermediate \<and> onceKin intermediate relative"
      "\<not> alive intermediate"
  shows "(\<exists> p. onceUnited wife p \<and> onceKin p relative \<and> \<not> alive p)"
  using assms by blast

end
