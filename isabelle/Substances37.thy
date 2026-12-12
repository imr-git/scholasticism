theory Substances37
  imports Main
begin

text \<open>What makes something an accident of a subject? The question has different answers for a separable
  feature, a dependent mode, and a description grounded in something external.\<close>

text \<open>DM XXXVII.1, paragraphs 2--5.\<close>
theorem physical_and_predicamental_accident:
  fixes PhysicalAccident IntrinsicNonessentialDetermination AccidentalCategoryMember :: "'a \<Rightarrow> bool"
    and q :: 'a
  assumes intrinsic_criterion: "\<forall> x. PhysicalAccident x \<longleftrightarrow> IntrinsicNonessentialDetermination x"
      and category_membership: "AccidentalCategoryMember q"
      and intrinsic_change_absent: "\<not> IntrinsicNonessentialDetermination q"
  shows "(\<forall> x. PhysicalAccident x \<longrightarrow> IntrinsicNonessentialDetermination x) \<and> \<not> (\<forall> x. AccidentalCategoryMember x \<longrightarrow> PhysicalAccident x)"
  using assms by blast

text \<open>DM XXXVII.1, paragraphs 2--5.\<close>
theorem common_physical_concept_and_extrinsic_denominations:
  fixes PhysicalAccident RealAccidentalEntity IntrinsicAccidentalMode
      HasIntrinsicNonessentialFeature AccidentalCategoryMember ConceptOfOneSharedIntrinsicNature
      :: "'a \<Rightarrow> bool"
    and IntrinsicFeatureIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and d :: 'a
  assumes intrinsic_cases: "\<forall> x. PhysicalAccident x \<longrightarrow> RealAccidentalEntity x \<or> IntrinsicAccidentalMode x"
      and entity_has_feature: "\<forall> x. RealAccidentalEntity x \<longrightarrow> HasIntrinsicNonessentialFeature x"
      and mode_has_feature: "\<forall> x. IntrinsicAccidentalMode x \<longrightarrow> HasIntrinsicNonessentialFeature x"
      and external_category_member: "AccidentalCategoryMember d"
      and no_intrinsic_basis: "\<not> (\<exists> k. IntrinsicFeatureIn k d)"
      and shared_concept_requires_common_feature: "\<forall> k. ConceptOfOneSharedIntrinsicNature k \<longrightarrow> (\<forall> x. AccidentalCategoryMember x \<longrightarrow> IntrinsicFeatureIn k x)"
  shows "(\<forall> x. PhysicalAccident x \<longrightarrow> HasIntrinsicNonessentialFeature x) \<and> \<not> (\<exists> k. ConceptOfOneSharedIntrinsicNature k)"
  using assms by blast

text \<open>DM XXXVII.2, paragraphs 3--11, 14--18.\<close>
theorem actual_and_aptitudinal_inherence:
  fixes AccidentExistingApartFrom SuitedToInhereIn ActuallyInheres ModalAccident
      ActuallyJoinedToBearer CharacterizesOnlyExternally
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e m s d :: 'a
  assumes separation: "AccidentExistingApartFrom e s"
      and aptitude_persists: "\<forall> x y. AccidentExistingApartFrom x y \<longrightarrow> SuitedToInhereIn x y \<and> \<not> ActuallyInheres x y"
      and dependent_mode: "ModalAccident m s"
      and mode_requires_bearer: "\<forall> x y. ModalAccident x y \<longrightarrow> ActuallyJoinedToBearer x y"
      and external_description: "CharacterizesOnlyExternally d s"
      and no_inherence_required: "\<forall> x y. CharacterizesOnlyExternally x y \<longrightarrow> \<not> ActuallyInheres x y"
  shows "(SuitedToInhereIn e s \<and> \<not> ActuallyInheres e s) \<and> ActuallyJoinedToBearer m s \<and> \<not> ActuallyInheres d s"
  using assms by blast

text \<open>DM XXXVII.2, paragraphs 11--17.\<close>
theorem affection_through_a_power:
  fixes ImmediatelyInheresIn FacultyOf AffectsThroughIntermediateBearer :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a f s :: 'a
  assumes immediate_bearer: "ImmediatelyInheresIn a f"
      and power_belongs_to_subject: "FacultyOf f s"
      and no_immediate_inherence: "\<not> ImmediatelyInheresIn a s"
      and mediated_dependence: "\<forall> x y z. ImmediatelyInheresIn x y \<longrightarrow> FacultyOf y z \<longrightarrow> AffectsThroughIntermediateBearer x z"
  shows "AffectsThroughIntermediateBearer a s \<and> \<not> ImmediatelyInheresIn a s"
  using assms by blast

end
