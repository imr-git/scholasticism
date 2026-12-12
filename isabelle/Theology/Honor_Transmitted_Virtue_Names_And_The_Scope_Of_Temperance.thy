theory Honor_Transmitted_Virtue_Names_And_The_Scope_Of_Temperance
  imports Divisions_Of_Prudence_Justice_And_Worship
begin

datatype ciceronian_heading = CicMagnificence | CicConfidence | CicPatience | CicPerseverance
datatype thomistic_heading = ThMagnanimity | ThMagnificence | ThPatience | ThPerseverance
fun corresponding_heading :: "ciceronian_heading \<Rightarrow> thomistic_heading" where
  "corresponding_heading CicMagnificence = ThMagnificence"
| "corresponding_heading CicConfidence = ThMagnanimity"
| "corresponding_heading CicPatience = ThPatience"
| "corresponding_heading CicPerseverance = ThPerseverance"

lemma recognizing_a_superiors_dignity_and_following_a_particular_command_have_different_conditions:
  fixes expressesHonor commandPresent obeysCommand :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "expressesHonor greeting"
    "\<not> commandPresent greeting"
    "\<forall> a. obeysCommand a \<longrightarrow> commandPresent a"
  shows "expressesHonor greeting \<and> \<not> (\<forall> a. expressesHonor a \<longrightarrow> obeysCommand a)"
  using assms by blast

lemma boasting_and_dissembling_by_understatement_can_depart_from_the_truth_in_opposite_directions:
  fixes actual inflated understated :: "nat"
  assumes "actual < inflated"
    "understated < actual"
  shows "(inflated \<noteq> actual \<and> understated \<noteq> actual) \<and> understated < inflated"
  using assms by arith

lemma naming_a_principal_act_of_fortitude_does_not_turn_every_instance_of_the_virtue_into_martyrdom:
  fixes martyrdom fortitude :: "'a \<Rightarrow> bool"
    and witness other :: "'a"
  assumes "\<forall> a. martyrdom a \<longrightarrow> fortitude a"
    "martyrdom witness"
    "fortitude other \<and> \<not> martyrdom other"
  shows "fortitude witness \<and> \<not> (\<forall> a. fortitude a \<longrightarrow> martyrdom a)"
  using assms by blast

lemma aquinas_replaces_confidence_with_magnanimity_while_preserving_a_one_to_one_correspondence_of_four_headings:
  "corresponding_heading CicConfidence = ThMagnanimity \<and>
    (\<forall>x y. corresponding_heading x = corresponding_heading y \<longrightarrow> x = y) \<and>
    (\<forall>y. \<exists>x. corresponding_heading x = y)"
proof -
  have one: "\<And>x y. corresponding_heading x = corresponding_heading y \<Longrightarrow> x = y"
    by (case_tac x; case_tac y; simp)
  have onto: "\<And>y. \<exists>x. corresponding_heading x = y"
  proof -
    fix y
    show "\<exists>x. corresponding_heading x = y" by (cases y; metis corresponding_heading.simps)
  qed
  from one onto show ?thesis by simp
qed

lemma excess_in_the_pursuit_of_greatness_has_several_named_faults_and_defect_has_another:
  fixes excess defect :: "'v \<Rightarrow> bool"
    and presumption ambition fainthearted :: "'v"
  assumes "excess presumption"
    "excess ambition"
    "presumption \<noteq> ambition"
    "defect fainthearted"
    "\<forall> v. defect v \<longrightarrow> \<not> excess v"
  shows "(\<exists> a d. excess a \<and> excess d \<and> a \<noteq> d) \<and> (\<exists> v. defect v \<and> \<not> excess v)"
  using assms by blast

lemma the_domain_of_sobriety_can_overlap_the_domain_of_abstinence_without_covering_it:
  fixes food drink underAbstinence underSobriety :: "'g \<Rightarrow> bool"
    and bread cup :: "'g"
  assumes "food bread \<and> \<not> drink bread"
    "drink cup"
    "\<forall> g. underAbstinence g \<longleftrightarrow> food g \<or> drink g"
    "\<forall> g. underSobriety g \<longleftrightarrow> drink g"
  shows "(underAbstinence cup \<and> underSobriety cup) \<and> (underAbstinence bread \<and> \<not> underSobriety bread)"
  using assms by blast

end
