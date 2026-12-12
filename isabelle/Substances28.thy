theory Substances28
  imports Main
begin

text \<open>What distinguishes a being that depends on a cause for its existence from one that exists
  independently? Suárez asks how far this contrast supports a division between finite and
  infinite perfection.\<close>

text \<open>DM XXVIII.1, paragraphs 3--8, 10--20.\<close>
theorem aseity_and_the_finite_infinite_division:
  fixes FinitePerfection UnlimitedPerfection Creature :: "'a \<Rightarrow> bool"
    and DependsForExistenceOn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes finite_iff_received: "FinitePerfection x \<longleftrightarrow> (\<exists> y. DependsForExistenceOn x y)"
      and unlimited_iff_not_finite: "UnlimitedPerfection x \<longleftrightarrow> \<not> FinitePerfection x"
      and creature_iff_received: "Creature x \<longleftrightarrow> (\<exists> y. DependsForExistenceOn x y)"
  shows "(UnlimitedPerfection x \<longleftrightarrow> \<not> (\<exists> y. DependsForExistenceOn x y)) \<and> (FinitePerfection x \<longleftrightarrow> Creature x)"
  using assms by blast

text \<open>DM XXVIII.1, paragraphs 8, 13--20.\<close>
theorem limitation_and_reception:
  fixes FinitePerfection :: "'a \<Rightarrow> bool"
    and BoundsPerfectionOf DegreeOfPerfectionReceivedBy DependsForExistenceOn
      MeasureOfReceivedPerfection
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes finite_iff_bounded: "FinitePerfection x \<longleftrightarrow> (\<exists> d. BoundsPerfectionOf d x)"
      and bounds_are_received: "\<forall> d. BoundsPerfectionOf d x \<longrightarrow> DegreeOfPerfectionReceivedBy d x"
      and received_degree_has_source: "\<forall> d. DegreeOfPerfectionReceivedBy d x \<longrightarrow> (\<exists> y. DependsForExistenceOn x y)"
      and received_being_has_measure: "\<forall> y. DependsForExistenceOn x y \<longrightarrow> (\<exists> d. MeasureOfReceivedPerfection d x)"
      and measure_bounds_perfection: "\<forall> d. MeasureOfReceivedPerfection d x \<longrightarrow> BoundsPerfectionOf d x"
  shows "FinitePerfection x \<longleftrightarrow> (\<exists> y. DependsForExistenceOn x y)"
  using assms by blast

text \<open>DM XXVIII.1, paragraphs 7--16.\<close>
theorem aseity_necessity_and_purity:
  fixes CanCeaseToExist WithdrawsOwnExistence :: "'a \<Rightarrow> bool"
    and DependsForExistenceOn ReceptiveConstituentOf CanWithholdContinuedExistence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes conditions_for_loss: "CanCeaseToExist x \<longrightarrow> WithdrawsOwnExistence x \<or> (\<exists> c. DependsForExistenceOn x c)"
      and no_self_withdrawal: "\<not> WithdrawsOwnExistence x"
      and capacity_requires_source: "\<forall> p. ReceptiveConstituentOf p x \<longrightarrow> (\<exists> c. DependsForExistenceOn x c)"
      and source_may_withhold: "\<forall> c. DependsForExistenceOn x c \<longrightarrow> CanWithholdContinuedExistence c x"
      and withdrawal_permits_loss: "\<forall> c. CanWithholdContinuedExistence c x \<longrightarrow> CanCeaseToExist x"
  shows "((\<not> (\<exists> c. DependsForExistenceOn x c)) \<longleftrightarrow> \<not> CanCeaseToExist x) \<and> ((\<not> (\<exists> c. DependsForExistenceOn x c)) \<longrightarrow> \<not> (\<exists> p. ReceptiveConstituentOf p x))"
  using assms by blast

text \<open>DM XXVIII.1, paragraphs 13--16.\<close>
theorem created_and_participated_being:
  fixes Created HasExistenceFromAnother ExistsThroughOwnNature :: "'a \<Rightarrow> bool"
    and ImmediatelyCreatedBy ComesFromCreatedConstituentsOf UltimatelyDependsForExistenceOn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x g :: 'a
  assumes routes_of_creation: "Created x \<longrightarrow> ImmediatelyCreatedBy x g \<or> ComesFromCreatedConstituentsOf x g"
      and direct_origin: "\<forall> y. ImmediatelyCreatedBy y g \<longrightarrow> UltimatelyDependsForExistenceOn y g"
      and indirect_origin: "\<forall> y. ComesFromCreatedConstituentsOf y g \<longrightarrow> UltimatelyDependsForExistenceOn y g"
      and dependence_implies_creation: "\<forall> y. UltimatelyDependsForExistenceOn y g \<longrightarrow> Created y"
      and participation_criterion: "HasExistenceFromAnother x \<longleftrightarrow> UltimatelyDependsForExistenceOn x g"
      and essential_existence_criterion: "ExistsThroughOwnNature x \<longleftrightarrow> \<not> HasExistenceFromAnother x"
  shows "(Created x \<longleftrightarrow> HasExistenceFromAnother x) \<and> (ExistsThroughOwnNature x \<longleftrightarrow> \<not> Created x)"
  using assms by blast

text \<open>DM XXVIII.2, paragraphs 7--16.\<close>
theorem exhaustive_in_substantial_perfection:
  fixes FinitePerfection InfinitePerfection :: "'a \<Rightarrow> bool"
    and DependsOn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes finite_iff_dependent: "FinitePerfection x \<longleftrightarrow> (\<exists> y. DependsOn x y)"
      and infinite_iff_independent: "InfinitePerfection x \<longleftrightarrow> \<not> (\<exists> y. DependsOn x y)"
  shows "(FinitePerfection x \<or> InfinitePerfection x) \<and> \<not> (FinitePerfection x \<and> InfinitePerfection x)"
  using assms by blast

text \<open>DM XXVIII.2, paragraphs 9--16.\<close>
theorem qualified_predication_by_nature:
  fixes HasNature CausesToExist :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and p d h :: 'a
  assumes divine_nature: "HasNature p d"
      and human_nature: "HasNature p h"
      and divine_origin: "\<not> (\<exists> c. CausesToExist c d)"
      and human_origin: "\<exists> c. CausesToExist c h"
  shows "(HasNature p d \<and> \<not> (\<exists> c. CausesToExist c d)) \<and> (HasNature p h \<and> (\<exists> c. CausesToExist c h)) \<and> d \<noteq> h"
  using assms by (metis)

text \<open>DM XXVIII.2, paragraphs 9--13.\<close>
theorem one_infinite_essence_in_distinct_relations:
  fixes HasAsItsEssence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and InfinitePerfection :: "'a \<Rightarrow> bool"
    and r s e :: 'a
  assumes relations_differ: "r \<noteq> s"
      and first_essence: "HasAsItsEssence r e"
      and second_essence: "HasAsItsEssence s e"
      and essence_is_unique: "\<forall> x a b. HasAsItsEssence x a \<longrightarrow> HasAsItsEssence x b \<longrightarrow> a = b"
      and unbounded_essence: "InfinitePerfection e"
  shows "r \<noteq> s \<and> (\<forall> a b. HasAsItsEssence r a \<longrightarrow> HasAsItsEssence s b \<longrightarrow> a = b \<and> InfinitePerfection a)"
  using assms by (metis)

text \<open>DM XXVIII.3, paragraphs 5--10, 14--22.\<close>
theorem intrinsic_but_ordered_attribution:
  fixes ExistsIntrinsically :: "'a \<Rightarrow> bool"
    and DependsForExistenceOn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g c :: 'a
  assumes source_exists: "ExistsIntrinsically g"
      and creature_exists: "ExistsIntrinsically c"
      and creature_depends: "DependsForExistenceOn c g"
      and source_independent: "\<forall> y. \<not> DependsForExistenceOn g y"
  shows "(ExistsIntrinsically g \<and> ExistsIntrinsically c) \<and> (DependsForExistenceOn c g \<and> \<not> DependsForExistenceOn g c)"
  using assms by blast

text \<open>DM XXVIII.3, paragraphs 14--17, 19--22.\<close>
theorem shared_concept_does_not_imply_uniformity:
  fixes ConceptAppliesTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and AppliesInTheSameSenseTo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and DependsOnAnotherForExistence :: "'a \<Rightarrow> bool"
    and g c k :: 'a
  assumes common_application: "ConceptAppliesTo k g \<and> ConceptAppliesTo k c"
      and uniformity_condition: "\<forall> x y. AppliesInTheSameSenseTo k x y \<longrightarrow> (DependsOnAnotherForExistence x \<longleftrightarrow> DependsOnAnotherForExistence y)"
      and creature_receives: "DependsOnAnotherForExistence c"
      and source_does_not_receive: "\<not> DependsOnAnotherForExistence g"
  shows "(ConceptAppliesTo k g \<and> ConceptAppliesTo k c) \<and> \<not> AppliesInTheSameSenseTo k g c"
  using assms by blast

end
