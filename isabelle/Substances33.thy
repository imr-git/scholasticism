theory Substances33
  imports Main
begin

text \<open>"Substance" can refer to an individual such as Socrates or to a kind such as human. Suárez asks
  what exists in its own right and what can be predicated of an individual as a whole.\<close>

text \<open>DM XXXIII.1, paragraphs 3--10, 13--20, 23--27.\<close>
theorem two_respects_of_substantial_completeness:
  fixes GenusOrSpecies DesignatesAWholeIndividual DenotesAWholeInPredication SpecificDifference
      DesignatesOnlyAConstituent
      :: "'a \<Rightarrow> bool"
    and k d :: 'a
  assumes kind_term: "GenusOrSpecies k"
      and kinds_designate_wholes: "\<forall> x. GenusOrSpecies x \<longrightarrow> DesignatesAWholeIndividual x"
      and whole_criterion: "\<forall> x. DesignatesAWholeIndividual x \<longrightarrow> DenotesAWholeInPredication x"
      and differentiating_feature: "SpecificDifference d"
      and difference_is_partial: "\<forall> x. SpecificDifference x \<longrightarrow> DesignatesOnlyAConstituent x"
      and partiality_excludes_completeness: "\<forall> x. DesignatesOnlyAConstituent x \<longrightarrow> \<not> DenotesAWholeInPredication x"
  shows "DenotesAWholeInPredication k \<and> \<not> DenotesAWholeInPredication d"
  using assms by blast

text \<open>DM XXXIII.1, paragraphs 6--15.\<close>
theorem completeness_of_nature_and_of_supposit:
  fixes CompleteAsANature NeedsAWayOfSubsisting AlreadyCompleteAsIndividualSubject :: "'a \<Rightarrow> bool"
    and n :: 'a
  assumes nature_complete: "CompleteAsANature n"
      and still_needs_subsistence: "NeedsAWayOfSubsisting n"
      and subsistence_condition: "\<forall> x. NeedsAWayOfSubsisting x \<longrightarrow> \<not> AlreadyCompleteAsIndividualSubject x"
  shows "\<not> (\<forall> x. CompleteAsANature x \<longrightarrow> AlreadyCompleteAsIndividualSubject x)"
  using assms by blast

text \<open>DM XXXIII.2, paragraphs 11--20, 24--27.\<close>
theorem priority_of_singular_substances:
  fixes ImmediatelySubsists Singular SecondSubstance ActuallyRealized :: "'a \<Rightarrow> bool"
    and Instantiates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and k :: 'a
  assumes individuals_subsist: "\<forall> x. ImmediatelySubsists x \<longrightarrow> Singular x"
      and kinds_are_general: "\<forall> x. SecondSubstance x \<longrightarrow> \<not> Singular x"
      and substantial_kind: "SecondSubstance k"
      and realization_requires_instance: "\<forall> x. SecondSubstance x \<longrightarrow> ActuallyRealized x \<longrightarrow> (\<exists> i. Singular i \<and> Instantiates i x)"
  shows "(\<not> ImmediatelySubsists k) \<and> (ActuallyRealized k \<longrightarrow> (\<exists> i. Singular i \<and> Instantiates i k))"
  using assms by blast

end
