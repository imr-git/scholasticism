theory Substances38
  imports Main
begin

text \<open>Substance can have priority over its accidents in explanation even when an accident is the first
  thing someone perceives. Temporal priority raises a third question.\<close>

text \<open>DM XXXVIII.1, paragraphs 2--8.\<close>
theorem possible_priority_and_coeval_accidents:
  fixes PresentAt Earlier :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and s a b t u :: 'a
  assumes subject_present: "PresentAt s t"
      and feature_initially_absent: "\<not> PresentAt a t"
      and feature_later_present: "PresentAt a u"
      and time_order: "Earlier t u"
      and accompanying_feature: "\<forall> v. PresentAt s v \<longleftrightarrow> PresentAt b v"
  shows "(\<exists> v w. Earlier v w \<and> PresentAt s v \<and> \<not> PresentAt a v \<and> PresentAt a w) \<and> \<not> (\<exists> v. PresentAt s v \<and> \<not> PresentAt b v)"
  using assms by blast

text \<open>DM XXXVIII.2, paragraphs 4--12.\<close>
theorem orders_of_knowing_substance_and_accident:
  fixes FullyKnowsAsAccidentAt UnderstandsSubstrateAt PerceivesConcreteFeatureAt ApprehendsAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and i a s t :: 'a
  assumes full_knowledge_requires_bearer: "\<forall> v. FullyKnowsAsAccidentAt i a v \<longrightarrow> UnderstandsSubstrateAt i s v"
      and perceives_feature: "PerceivesConcreteFeatureAt i a t"
      and bearer_not_yet_understood: "\<not> UnderstandsSubstrateAt i s t"
      and perception_enables_recognition: "\<forall> v. PerceivesConcreteFeatureAt i a v \<longrightarrow> ApprehendsAt i a v"
  shows "ApprehendsAt i a t \<and> \<not> FullyKnowsAsAccidentAt i a t"
  using assms by blast

text \<open>DM XXXVIII.2, paragraphs 4--12.\<close>
theorem priority_in_a_definition_and_in_experience:
  fixes AccidentOf DefinitionRequires :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and PerceptuallyLearnsBefore :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a s i :: 'a
  assumes accident_has_bearer: "AccidentOf a s"
      and definition_requires_bearer: "\<forall> x y. AccidentOf x y \<longrightarrow> DefinitionRequires x y"
      and reverse_requirement_absent: "\<not> DefinitionRequires s a"
      and order_of_learning: "PerceptuallyLearnsBefore i a s"
  shows "(DefinitionRequires a s \<and> \<not> DefinitionRequires s a) \<and> PerceptuallyLearnsBefore i a s"
  using assms by blast

end
