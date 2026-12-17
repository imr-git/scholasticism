theory Aquinas_SupplementAdoptiveHouseholdRelations
  imports Aquinas_SupplementAdoptionAndSuccession
begin

lemma denying_a_relationship_between_the_two_parents_proves_only_the_failure_of_that_particular_extension:
  fixes firstPair otherPair :: "'e"
    and linkedThroughAdoption :: "'e \<Rightarrow> bool"
  assumes "\<not> linkedThroughAdoption firstPair"
      "linkedThroughAdoption otherPair \<longrightarrow> linkedThroughAdoption firstPair"
  shows "\<not> linkedThroughAdoption otherPair"
  using assms by blast

lemma a_collateral_bar_that_expires_conflicts_only_with_a_universal_requirement_of_permanence:
  fixes pair :: "'e"
    and barredAtFirst barredAfterEmancipation :: "'e \<Rightarrow> bool"
  assumes "barredAtFirst pair \<and> \<not> barredAfterEmancipation pair"
  shows "\<not> ((\<forall> x. barredAtFirst x \<longrightarrow> barredAfterEmancipation x))"
  using assms by blast

lemma inability_to_exercise_an_office_excludes_reception_of_a_relationship_only_under_the_objections_cross_institutional_analogy:
  fixes wife :: "'e"
    and mayAdopt receivesRelation :: "'e \<Rightarrow> bool"
  assumes "\<not> mayAdopt wife"
      "(\<forall> x. receivesRelation x \<longrightarrow> mayAdopt x)"
  shows "\<not> receivesRelation wife"
  using assms by blast

lemma spiritual_kinships_greater_strength_would_limit_adoption_only_if_extent_to_descendants_followed_strength:
  fixes spiritual legal :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and reachesGrandchild :: "'e \<Rightarrow> bool"
  assumes "strength legal < strength spiritual"
      "\<not> reachesGrandchild spiritual"
      "(\<forall> x y. strength x < strength y \<longrightarrow> reachesGrandchild x \<longrightarrow> reachesGrandchild y)"
  shows "\<not> reachesGrandchild legal"
  using assms by blast

lemma the_contrary_uses_affinity_with_bodily_generation_as_its_respect_of_comparison:
  fixes spiritual legal :: "'e"
    and proximityToBodilyDescent :: "'e \<Rightarrow> nat"
    and extendsToOtherPerson :: "'e \<Rightarrow> bool"
  assumes "proximityToBodilyDescent spiritual < proximityToBodilyDescent legal"
      "extendsToOtherPerson spiritual"
      "(\<forall> x y. proximityToBodilyDescent x < proximityToBodilyDescent y \<longrightarrow> extendsToOtherPerson x \<longrightarrow> extendsToOtherPerson y)"
  shows "extendsToOtherPerson legal"
  using assms by blast

lemma the_authority_cited_by_lombard_supports_a_pair_beyond_the_immediate_adoptive_parent_and_child:
  fixes naturalChild adoptedChild :: "'e"
    and childrenOfSameAdopter forbiddenPair :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "childrenOfSameAdopter naturalChild adoptedChild"
      "(\<forall> x y. childrenOfSameAdopter x y \<longrightarrow> forbiddenPair x y)"
  shows "(\<exists> x y. childrenOfSameAdopter x y \<and> forbiddenPair x y)"
  using assms by blast

datatype adoption_relation_kind = DescendingAdoptiveRelation | CollateralAdoptiveRelation | AffinalAdoptiveRelation
datatype shared_adoptive_power = SharedPowerRemains | EndedByEmancipation | EndedByDeath
fun reported_adoptive_bar :: "adoption_relation_kind \<Rightarrow> shared_adoptive_power \<Rightarrow> bool" where
 "reported_adoptive_bar DescendingAdoptiveRelation household = True" |
 "reported_adoptive_bar AffinalAdoptiveRelation household = True" |
 "reported_adoptive_bar CollateralAdoptiveRelation SharedPowerRemains = True" |
 "reported_adoptive_bar CollateralAdoptiveRelation EndedByEmancipation = False" |
 "reported_adoptive_bar CollateralAdoptiveRelation EndedByDeath = False"
lemma emancipation_or_death_ends_the_collateral_adoptive_bar_but_leaves_the_direct_and_affinal_categories_in_force:
 "(\<forall>household. reported_adoptive_bar DescendingAdoptiveRelation household \<and> reported_adoptive_bar AffinalAdoptiveRelation household) \<and>
   reported_adoptive_bar CollateralAdoptiveRelation SharedPowerRemains \<and>
   \<not> reported_adoptive_bar CollateralAdoptiveRelation EndedByEmancipation \<and>
   \<not> reported_adoptive_bar CollateralAdoptiveRelation EndedByDeath"
 by simp

lemma retaining_two_relations_of_parenthood_and_transferring_exclusive_household_power_do_not_support_the_same_coparental_inference:
  fixes baptism adoption :: "'e"
    and retainsNaturalPower transfersPower :: "'e \<Rightarrow> bool"
  assumes "retainsNaturalPower baptism \<and> \<not> transfersPower baptism"
      "transfersPower adoption \<and> \<not> retainsNaturalPower adoption"
  shows "((\<exists> x. retainsNaturalPower x \<and> \<not> transfersPower x)) \<and> ((\<exists> x. transfersPower x \<and> \<not> retainsNaturalPower x))"
  using assms by blast

lemma a_princely_exception_supplies_a_counterexample_to_an_absolute_rule_about_a_womans_power_to_adopt:
  fixes woman :: "'e"
    and hasConcession mayAdopt :: "'e \<Rightarrow> bool"
  assumes "hasConcession woman"
      "(\<forall> x. hasConcession x \<longrightarrow> mayAdopt x)"
  shows "mayAdopt woman"
  using assms by blast

lemma a_dependent_grandchild_of_an_adopted_parent_can_pass_under_the_adopters_household_power:
  fixes adopter adopted grandchild :: "'e"
    and hasPower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasPower adopted grandchild"
      "hasPower adopter adopted"
      "(\<forall> x. hasPower adopter adopted \<longrightarrow> hasPower adopted x \<longrightarrow> hasPower adopter x)"
  shows "hasPower adopter grandchild"
  using assms by blast

end
