theory The_Eclipse_The_Falling_Stone_And_The_Payment_Of_A_Debt
  imports Moral_Habit_Distinctions Revelation_And_Science The_Rational_Principle_And_The_Species_Of_The_Act
begin

datatype medical_condition = HealthyCondition | DiseasedCondition
fun opposite_condition :: "medical_condition \<Rightarrow> medical_condition" where
  "opposite_condition HealthyCondition = DiseasedCondition" |
  "opposite_condition DiseasedCondition = HealthyCondition"

lemma a_medical_inquiry_closed_under_the_opposed_condition_covers_both:
  assumes "examines start" "\<forall>c. examines c \<longrightarrow> examines (opposite_condition c)"
  shows "examines HealthyCondition \<and> examines DiseasedCondition \<and> HealthyCondition \<noteq> DiseasedCondition"
  using assms by (cases start) force+

datatype shadow_view = AlongAxis | AcrossAxis
fun shadow_profile :: "nat \<Rightarrow> nat \<Rightarrow> shadow_view \<Rightarrow> nat \<times> nat" where
  "shadow_profile a c AlongAxis = (a,a)" | "shadow_profile a c AcrossAxis = (a,c)"
definition circular_profile :: "nat \<times> nat \<Rightarrow> bool" where "circular_profile s = (fst s = snd s)"

lemma an_axial_circle_leaves_open_what_a_second_profile_can_determine:
  shows "((\<forall>v. circular_profile (shadow_profile a c v)) = (a = c)) \<and>
    (\<exists>(b::nat) (d::nat). 0 < d \<and> circular_profile (shadow_profile b d AlongAxis) \<and>
    \<not> circular_profile (shadow_profile b d AcrossAxis))"
proof -
  have all: "(\<forall>v. circular_profile (shadow_profile a c v)) = (a = c)"
    unfolding circular_profile_def by (metis shadow_profile.simps fst_conv snd_conv shadow_view.exhaust)
  have example: "0 < (1::nat) \<and> circular_profile (shadow_profile 2 1 AlongAxis) \<and> \<not> circular_profile (shadow_profile 2 1 AcrossAxis)"
    by (simp add: circular_profile_def)
  show ?thesis using all example by blast
qed

lemma equal_settling_under_changes_of_direction_gives_one_boundary_radius:
  fixes radius :: "'d \<Rightarrow> 'r" and moves :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "\<forall>d. moves direction d" "\<forall>x y. moves x y \<longrightarrow> radius x = radius y"
  shows "\<exists>r. \<forall>d. radius d = r"
  apply (rule exI[where x="radius direction"])
  using assms by metis

lemma inward_motion_alone_does_not_determine_a_spherical_boundary:
  shows "\<exists>(l::nat) (r::nat) (f::nat) (g::nat). f < l \<and> g < r \<and> l=r \<and> f\<noteq>g"
  apply (rule exI[where x=3])
  apply (rule exI[where x=3])
  apply (rule exI[where x=1])
  apply (rule exI[where x=2])
  by simp

lemma the_conclusion_shared_by_two_demonstrations_does_not_determine_the_middle:
  assumes "proves sky round" "proves earth round" "middle sky = shadow" "middle earth = fall" "shadow \<noteq> fall"
  shows "sky \<noteq> earth \<and> \<not> (\<exists>recover. \<forall>d c. proves d c \<longrightarrow> recover c = middle d)"
proof -
  have two: "sky \<noteq> earth" using agreement_about_the_earth_leaves_two_kinds_of_demonstration[where proves=proves and middle=middle and astronomy=sky and physics=earth and earth_round=round and mathematical=shadow and physical=fall, OF assms] by blast
  have no: "\<not> (\<exists>recover. \<forall>d c. proves d c \<longrightarrow> recover c = middle d)" using assms by metis
  show ?thesis using two no by blast
qed

lemma identity_of_the_material_object_is_compatible_with_different_habit_species:
  assumes "\<forall>h. aspect h = mark (species h)" "matter a = matter b" "aspect a \<noteq> aspect b"
  shows "matter a = matter b \<and> species a \<noteq> species b"
  using formal_object_distinguishes_habits[where object=aspect and characteristic=mark and species=species and h=a and k=b, OF assms(1,3)] assms(2) by blast

lemma the_external_payment_does_not_determine_the_end_of_the_interior_act:
  fixes matter endSought :: "'a \<Rightarrow> 'o" and outward inward :: "'o \<Rightarrow> 'k"
  assumes same: "matter gift = matter due" and ends: "inward (endSought gift) \<noteq> inward (endSought due)"
  shows "\<not> (\<exists>infer. \<forall>a. inward (endSought a) = infer (outward (matter a)))"
proof -
  have distinction: "\<not> (\<forall>a b. outward (matter a) = outward (matter b) \<longrightarrow> inward (endSought a) = inward (endSought b))"
    using one_exterior_kind_can_serve_different_interior_choices_as_in_alms_and_vainglory[where
      matter=matter and goal=endSought and classMatter=outward and classGoal=inward and
      almsForRelief=gift and almsForGlory=due, OF same ends] by blast
  show ?thesis using distinction by metis
qed

lemma a_difference_in_any_specifying_respect_excludes_identity_of_habit_species:
  assumes "active a \<noteq> active b \<or> nature a \<noteq> nature b \<or> formalObject a \<noteq> formalObject b"
  shows "a \<noteq> b" using assms by auto

end
