theory First_Fault_And_Pride
  imports Pride_And_Its_Causality
begin

lemma an_inward_disorder_can_precede_the_outward_act_of_disobedience:
  fixes inordinateAspiration pride precedes :: "'a \<Rightarrow> bool"
    and interiorMotion :: "'a"
  assumes "inordinateAspiration interiorMotion"
    "\<forall> a. inordinateAspiration a \<longrightarrow> pride a"
    "precedes interiorMotion"
  shows "\<exists> a. pride a \<and> precedes a"
  using assms by blast

lemma imitation_of_god_and_equality_with_god_are_different_senses_of_likeness:
  fixes seeksParticipatedLikeness demandsAbsoluteEquality :: "'a \<Rightarrow> bool"
    and aspiration :: "'a"
  assumes "seeksParticipatedLikeness aspiration"
    "\<not> demandsAbsoluteEquality aspiration"
  shows "\<not> (\<forall> a. seeksParticipatedLikeness a \<longrightarrow> demandsAbsoluteEquality a)"
  using assms by blast

lemma exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind:
  fixes maximalByCircumstance maximalByKind :: "'a \<Rightarrow> bool"
    and firstFault :: "'a"
  assumes "maximalByCircumstance firstFault"
    "\<not> maximalByKind firstFault"
  shows "\<not> (\<forall> a. maximalByCircumstance a \<longrightarrow> maximalByKind a)"
  using assms by blast

lemma a_common_kind_of_fault_does_not_fix_every_comparison_of_persons:
  fixes kind :: "'a \<Rightarrow> 'k"
    and graverUnderOneAspect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "kind first = kind second"
    "graverUnderOneAspect first second"
    "\<forall> a. \<not> graverUnderOneAspect a a"
  shows "kind first = kind second \<and> first \<noteq> second"
  using assms by metis

end
