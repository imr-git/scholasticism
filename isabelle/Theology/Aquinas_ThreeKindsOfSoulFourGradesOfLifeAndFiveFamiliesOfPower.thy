theory Aquinas_ThreeKindsOfSoulFourGradesOfLifeAndFiveFamiliesOfPower
  imports Aquinas_WhatRemainsOfAPowerWhenItsOrganIsLost
begin

lemma three_kinds_of_soul_would_limit_the_kinds_of_power_to_three_only_under_a_one_to_one_assignment:
  fixes sense appetite :: "'person"
    and grade :: "'person \<Rightarrow> 'kind"
  assumes "grade sense = grade appetite"
    "sense \<noteq> appetite"
  shows "\<not> (\<forall> x y. grade x = grade y \<longrightarrow> x = y) \<and> (\<exists> p q. grade p = grade q \<and> p \<noteq> q)"
  using assms by blast

lemma the_four_marks_by_which_something_is_called_living_exclude_appetite_only_if_each_kind_of_power_has_its_own_independent_mark:
  fixes subject :: "'kind"
    and senses appetite alive :: "'kind \<Rightarrow> bool"
  assumes "senses subject"
    "\<forall> x. senses x \<longrightarrow> alive x"
    "\<forall> x. senses x \<longrightarrow> appetite x"
  shows "(alive subject \<and> appetite subject) \<and> (\<exists> x. senses x \<and> appetite x \<and> alive x)"
  using assms by blast

lemma a_preference_attributed_to_the_eye_in_sirach_would_exclude_a_special_appetite_only_if_every_preference_were_of_one_kind:
  fixes eye :: "'person"
    and beauty crop :: "'kind"
    and pleasant attracts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and special :: "'person \<Rightarrow> bool"
  assumes "pleasant eye beauty \<and> pleasant eye crop"
    "\<forall> p x. pleasant p x \<longrightarrow> attracts p x"
    "\<forall> p. (\<exists> x. attracts p x) \<longrightarrow> \<not> special p"
  shows "(attracts eye beauty \<and> attracts eye crop) \<and> \<not> special eye"
  using assms by blast

lemma a_desire_that_initiates_motion_excludes_a_further_motor_capacity_only_if_initiation_is_sufficient_for_execution:
  fixes animal :: "'kind"
    and perceives desires executes :: "'kind \<Rightarrow> bool"
  assumes "perceives animal"
    "desires animal"
    "\<forall> x. perceives x \<longrightarrow> desires x \<longrightarrow> executes x"
  shows "executes animal \<and> (\<exists> x. perceives x \<and> desires x \<and> executes x)"
  using assms by blast

datatype vital_family_78 = Nutrition78 | Sensation78 | Appetite78 | Locomotion78 | Intellect78
datatype grade_of_life_78 = Plant78 | FixedAnimal78 | MobileAnimal78 | Human78
fun vital_families_of_grade_78 :: "grade_of_life_78 \<Rightarrow> vital_family_78 list" where
  "vital_families_of_grade_78 Plant78 = [Nutrition78]" |
  "vital_families_of_grade_78 FixedAnimal78 = [Nutrition78,Sensation78,Appetite78]" |
  "vital_families_of_grade_78 MobileAnimal78 = [Nutrition78,Sensation78,Appetite78,Locomotion78]" |
  "vital_families_of_grade_78 Human78 = [Nutrition78,Sensation78,Appetite78,Locomotion78,Intellect78]"

lemma the_five_families_named_by_aristotle_are_distinct_members_of_the_complete_inventory:
  shows "length (vital_families_of_grade_78 Human78) = 5 \<and> distinct (vital_families_of_grade_78 Human78) \<and> (\<forall>f. f \<in> set (vital_families_of_grade_78 Human78))"
proof -
  have all: "\<forall>f. f \<in> set (vital_families_of_grade_78 Human78)" by (intro allI; rename_tac f; case_tac f; simp)
  show ?thesis using all by simp
qed

lemma three_grades_of_operation_differ_by_use_of_an_organ_and_use_of_a_bodily_quality_as_instrument:
  fixes nutrition perception thought :: "'kind"
    and organic usesQuality :: "'kind \<Rightarrow> bool"
  assumes "organic nutrition \<and> usesQuality nutrition"
    "organic perception \<and> \<not> usesQuality perception"
    "\<not> organic thought"
  shows "(nutrition \<noteq> perception \<and> perception \<noteq> thought \<and> nutrition \<noteq> thought) \<and> \<not> (\<forall> x. organic x \<longrightarrow> usesQuality x)"
  using assms by metis

lemma a_sensible_thing_beyond_ones_own_body_and_an_intelligible_thing_beyond_sense_separate_three_ranges:
  fixes distant intelligibleOnly :: "'kind"
    and own sensible intelligible :: "'kind \<Rightarrow> bool"
  assumes "(\<forall> x. own x \<longrightarrow> sensible x) \<and> (\<forall> x. sensible x \<longrightarrow> intelligible x)"
    "sensible distant \<and> \<not> own distant"
    "intelligible intelligibleOnly \<and> \<not> sensible intelligibleOnly"
  shows "(\<not> (\<forall> x. sensible x \<longrightarrow> own x) \<and> \<not> (\<forall> x. intelligible x \<longrightarrow> sensible x)) \<and> intelligible distant \<and> distant \<noteq> intelligibleOnly"
  using assms by metis

lemma an_exterior_good_can_be_represented_desired_and_eventually_reached_in_three_distinct_relations:
  fixes early late :: "'kind"
    and represented desired reached :: "'kind \<Rightarrow> bool"
  assumes "represented early \<and> desired early \<and> \<not> reached early"
    "reached late"
  shows "(represented early \<and> desired early \<and> \<not> reached early) \<and> early \<noteq> late \<and> \<not> (\<forall> t. represented t \<longrightarrow> desired t \<longrightarrow> reached t)"
  using assms by metis

lemma the_four_grades_yield_one_three_four_and_five_families_while_sensation_and_appetite_enter_together:
  shows "map (\<lambda>g. length (vital_families_of_grade_78 g)) [Plant78,FixedAnimal78,MobileAnimal78,Human78] = [1,3,4,5] \<and>
    (\<forall>g. Appetite78 \<in> set (vital_families_of_grade_78 g) \<longleftrightarrow> Sensation78 \<in> set (vital_families_of_grade_78 g)) \<and>
    (Sensation78 \<in> set (vital_families_of_grade_78 FixedAnimal78) \<and> Locomotion78 \<notin> set (vital_families_of_grade_78 FixedAnimal78))"
proof -
  have h: "\<forall>g. Appetite78 \<in> set (vital_families_of_grade_78 g) \<longleftrightarrow> Sensation78 \<in> set (vital_families_of_grade_78 g)" by (intro allI; rename_tac g; case_tac g; simp)
  show ?thesis using h by simp
qed

lemma the_eyes_inclination_to_its_act_of_seeing_and_the_animals_desire_for_the_thing_seen_can_have_different_termini:
  fixes food likeness :: "'kind"
    and permitsSight satisfiesWant :: "'kind \<Rightarrow> bool"
  assumes "permitsSight likeness \<and> \<not> satisfiesWant likeness"
    "satisfiesWant food"
  shows "(permitsSight likeness \<and> \<not> satisfiesWant likeness) \<and> food \<noteq> likeness \<and> \<not> (\<forall> x. permitsSight x \<longrightarrow> satisfiesWant x)"
  using assms by metis

lemma a_fixed_animal_has_appetite_and_sense_without_the_bodily_ability_to_execute_locomotion:
  fixes fixed :: "'kind"
    and senses desires locomotive :: "'kind \<Rightarrow> bool"
  assumes "senses fixed"
    "\<forall> x. senses x \<longrightarrow> desires x"
    "\<not> locomotive fixed"
  shows "(senses fixed \<and> desires fixed \<and> \<not> locomotive fixed) \<and> \<not> (\<forall> x. senses x \<longrightarrow> desires x \<longrightarrow> locomotive x)"
  proof -
  note h = appetite_adds_a_faculty_without_an_extra_grade_of_sensitive_life[where sensitive=senses and appetite=desires and localMotion=locomotive and shellfish=fixed, OF assms]
  show ?thesis using h assms by blast
qed

end
