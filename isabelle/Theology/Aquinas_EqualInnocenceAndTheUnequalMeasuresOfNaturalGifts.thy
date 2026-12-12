theory Aquinas_EqualInnocenceAndTheUnequalMeasuresOfNaturalGifts
  imports Aquinas_TheReachOfCommandAndTheUseOfCreatedThings
begin

lemma freedom_from_punitive_superiority_is_compatible_with_a_difference_of_age_between_innocent_people:
  fixes parent child :: "'human"
    and age :: "'human \<Rightarrow> nat"
    and guilty liable :: "'human \<Rightarrow> bool"
  assumes "\<not> guilty parent \<and> \<not> guilty child"
    "\<forall> x. liable x \<longrightarrow> guilty x"
    "age child < age parent"
  shows "(\<not> liable child \<and> \<not> liable parent) \<and> age child \<noteq> age parent \<and> \<not> (\<forall> x y. \<not> guilty x \<longrightarrow> \<not> guilty y \<longrightarrow> age x = age y)"
  using assms by (metis less_irrefl)

lemma sirachs_link_between_likeness_and_love_does_not_make_like_degree_a_necessary_condition_of_loving:
  fixes father child :: "'human"
    and alike loves :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
  assumes "\<forall> x y. alike x y \<longrightarrow> loves x y"
    "loves father child \<and> loves child father"
    "\<not> alike father child"
  shows "(\<forall> x y. alike x y \<longrightarrow> loves x y) \<and> (loves father child \<and> loves child father) \<and> \<not> (\<forall> x y. loves x y \<longrightarrow> alike x y)"
  using assms by blast

lemma eliminating_punishment_and_defect_eliminates_all_inequality_only_if_the_two_causes_exhaust_its_possibilities:
  fixes gift :: "'difference"
    and occurs penal defective generous :: "'difference \<Rightarrow> bool"
  assumes "generous gift \<and> \<not> penal gift \<and> \<not> defective gift"
    "\<forall> d. generous d \<longrightarrow> occurs d"
  shows "(occurs gift \<and> \<not> penal gift \<and> \<not> defective gift) \<and> \<not> (\<forall> d. occurs d \<longrightarrow> (penal d \<or> defective d))"
  using assms by blast

lemma a_definition_of_order_which_assigns_a_place_to_equals_and_unequals_needs_a_further_premise_to_require_unequal_members:
  fixes first second :: "'individual"
    and assigned proper :: "'individual \<Rightarrow> 'place"
    and rank :: "'individual \<Rightarrow> nat"
  assumes "\<forall> x. assigned x = proper x"
    "rank first = rank second"
    "assigned first \<noteq> assigned second"
  shows "(assigned first = proper first \<and> assigned second = proper second) \<and> (first \<noteq> second \<and> rank first = rank second) \<and> \<not> (\<forall> x y. assigned x \<noteq> assigned y \<longrightarrow> rank x \<noteq> rank y)"
  using assms by blast

lemma successive_births_suffice_for_distinct_bodily_stages_in_people_who_are_both_wholly_sound:
  fixes child adult :: "'human"
    and stage :: "'human \<Rightarrow> 'phase"
    and sound :: "'human \<Rightarrow> bool"
  assumes "sound child \<and> sound adult"
    "stage child \<noteq> stage adult"
  shows "(\<exists> x y. sound x \<and> sound y \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. sound x \<longrightarrow> sound y \<longrightarrow> stage x = stage y)"
  using natural_variation_is_compatible_with_original_integrity[where child=child and adult=adult and bodilyStage=stage and integrity=sound, OF assms] assms by blast

lemma unequal_attention_can_yield_unequal_progress_without_either_learner_falling_below_the_required_measure:
  fixes first second :: "'human"
    and attention progress :: "'human \<Rightarrow> nat"
    and due :: "nat"
  assumes "attention first < attention second"
    "\<forall> x y. attention x < attention y \<longrightarrow> progress x < progress y"
    "due \<le> progress first"
  shows "progress first < progress second \<and> due \<le> progress first \<and> due \<le> progress second"
  using assms by (meson le_less_trans less_imp_le)

lemma gregorys_rule_quantifies_over_the_fault_which_licenses_coercion_while_leaving_other_differences_in_place:
  fixes parent child :: "'human"
    and age :: "'human \<Rightarrow> nat"
    and guilty liable :: "'human \<Rightarrow> bool"
  assumes "\<not> guilty parent \<and> \<not> guilty child"
    "\<forall> x. liable x \<longrightarrow> guilty x"
    "age child < age parent"
  shows "\<not> liable parent \<and> \<not> liable child \<and> \<not> (\<forall> x y. \<not> guilty x \<longrightarrow> \<not> guilty y \<longrightarrow> age x = age y)"
  using freedom_from_punitive_superiority_is_compatible_with_a_difference_of_age_between_innocent_people[where parent=parent and child=child and age=age and guilty=guilty and liable=liable, OF assms] by blast

lemma greater_paternal_love_than_fraternal_love_can_coexist_with_a_lesser_return_from_the_child:
  fixes parentToChild childToParent brotherToBrother returnOfBrother :: "nat"
  assumes "brotherToBrother < parentToChild"
    "childToParent < parentToChild"
    "brotherToBrother = returnOfBrother"
  shows "(brotherToBrother = returnOfBrother \<and> childToParent \<noteq> parentToChild) \<and> brotherToBrother < parentToChild \<and> \<not> (parentToChild \<le> brotherToBrother)"
  using assms by auto

lemma a_higher_gift_can_vary_the_order_of_recipients_without_either_being_punished_or_lacking_a_due_perfection:
  fixes lesser greater threshold :: "nat"
    and punishedLesser punishedGreater :: "bool"
  assumes "threshold \<le> lesser \<and> lesser < greater"
    "\<not> punishedLesser \<and> \<not> punishedGreater"
  shows "(threshold \<le> lesser \<and> threshold \<le> greater) \<and> lesser \<noteq> greater \<and> \<not> punishedLesser \<and> \<not> punishedGreater"
  using assms by auto

end
