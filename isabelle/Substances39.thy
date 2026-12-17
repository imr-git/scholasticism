theory Substances39
  imports Main
begin

text \<open>Do Aristotle’s nine categories capture the basic ways an accident can characterize a substance?
  Suárez tests both their coverage and the claim that all nine have one common intrinsic nature.\<close>

text \<open>DM XXXIX.1, paragraphs 8--9, 13--20.\<close>
theorem categorical_immediacy_with_crosscutting_divisions:
  fixes InHighestGenus OnSameSideOfDivision :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b k l :: 'a
  assumes first_category: "InHighestGenus a k"
      and second_category: "InHighestGenus b l"
      and distinct_categories: "k \<noteq> l"
      and shared_classification: "OnSameSideOfDivision a b"
  shows "\<not> (\<forall> x y i j. OnSameSideOfDivision x y \<longrightarrow> InHighestGenus x i \<longrightarrow> InHighestGenus y j \<longrightarrow> i = j)"
  using assms by (metis)

text \<open>DM XXXIX.1, paragraphs 5--9, 16--20.\<close>
theorem no_common_intermediate_genus_of_first_diverse_genera:
  fixes DistinctBasicCategories SpecifiesGenericNatureOf IntermediateEssentialKindOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and k l :: 'a
  assumes basic_categories: "DistinctBasicCategories k l"
      and no_common_generic_nature: "\<forall> x y. DistinctBasicCategories x y \<longrightarrow> \<not> (\<exists> d. SpecifiesGenericNatureOf d x \<and> SpecifiesGenericNatureOf d y)"
      and genus_specifies_nature: "\<forall> p x. IntermediateEssentialKindOf p x \<longrightarrow> SpecifiesGenericNatureOf p x"
  shows "\<not> (\<exists> p. IntermediateEssentialKindOf p k \<and> IntermediateEssentialKindOf p l)"
  using assms by blast

text \<open>DM XXXIX.2, paragraphs 18--24, 29--34, 36--43.\<close>
theorem inductive_sufficiency_of_the_nine_genera:
  fixes CategoricalAccident IntrinsicForm ExternallyGroundedDescription Quantity Quality Relation
      FallsUnderRemainingSixCategories Acts Undergoes Where When Position WearingOrEquipment
      :: "'a \<Rightarrow> bool"
  assumes initial_survey: "\<forall> x. CategoricalAccident x \<longrightarrow> IntrinsicForm x \<or> ExternallyGroundedDescription x"
      and intrinsic_inventory: "\<forall> x. IntrinsicForm x \<longrightarrow> Quantity x \<or> Quality x \<or> Relation x \<or> FallsUnderRemainingSixCategories x"
      and external_inventory: "\<forall> x. CategoricalAccident x \<longrightarrow> ExternallyGroundedDescription x \<longrightarrow> Quantity x \<or> Quality x \<or> Relation x \<or> FallsUnderRemainingSixCategories x"
      and remaining_six: "\<forall> x. FallsUnderRemainingSixCategories x \<longleftrightarrow> Acts x \<or> Undergoes x \<or> Where x \<or> When x \<or> Position x \<or> WearingOrEquipment x"
  shows "\<forall> x. CategoricalAccident x \<longrightarrow> Quantity x \<or> Quality x \<or> Relation x \<or> Acts x \<or> Undergoes x \<or> Where x \<or> When x \<or> Position x \<or> WearingOrEquipment x"
  using assms by blast

text \<open>DM XXXIX.2, paragraphs 32--40.\<close>
theorem extrinsic_denomination_needs_three_conditions:
  fixes NewExternallyGroundedCategory SimplePredication CharacterizesSubjectInItsOwnRight
      ReducibleToKnownKind
      :: "'a \<Rightarrow> bool"
    and d :: 'a
  assumes conditions_for_new_category: "NewExternallyGroundedCategory d \<longrightarrow> SimplePredication d \<and> CharacterizesSubjectInItsOwnRight d \<and> \<not> ReducibleToKnownKind d"
      and failed_condition: "\<not> SimplePredication d \<or> (\<not> CharacterizesSubjectInItsOwnRight d) \<or> ReducibleToKnownKind d"
  shows "\<not> NewExternallyGroundedCategory d"
  using assms by blast

text \<open>DM XXXIX.3, paragraphs 12--18.\<close>
theorem analogy_across_all_genera_and_local_univocity:
  fixes SameSenseAcrossAllCategories :: "bool"
    and CategoricalAccident IntrinsicallyModifiesBearer :: "'a \<Rightarrow> bool"
    and BothIntrinsicallyModifyABearer SameSenseAsIntrinsicModification :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b q k :: 'a
  assumes uniformity_test: "SameSenseAcrossAllCategories \<longrightarrow> (\<forall> x y. CategoricalAccident x \<longrightarrow> CategoricalAccident y \<longrightarrow> (IntrinsicallyModifiesBearer x \<longleftrightarrow> IntrinsicallyModifiesBearer y))"
      and intrinsic_example: "CategoricalAccident a"
      and external_example: "CategoricalAccident b"
      and intrinsic_determination: "IntrinsicallyModifiesBearer a"
      and external_determination: "\<not> IntrinsicallyModifiesBearer b"
      and two_intrinsic_forms: "BothIntrinsicallyModifyABearer q k"
      and restricted_common_sense: "\<forall> x y. BothIntrinsicallyModifyABearer x y \<longrightarrow> SameSenseAsIntrinsicModification x y"
  shows "(\<not> SameSenseAcrossAllCategories) \<and> SameSenseAsIntrinsicModification q k"
  using assms by blast

end
