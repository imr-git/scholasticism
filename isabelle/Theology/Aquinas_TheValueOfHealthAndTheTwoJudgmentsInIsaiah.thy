theory Aquinas_TheValueOfHealthAndTheTwoJudgmentsInIsaiah
  imports Aquinas_TheLostPerfectionTheRemainingSubjectAndItsAptitude Lombard_Firmament_And_Sabbath_Arguments Lombard_First_Evil_And_Privation_Arguments
begin

lemma greater_praise_for_health_after_a_wound_leaves_the_wound_without_intrinsic_goodness:
  fixes health wound :: "'kind"
    and createdGood intrinsicallyGood inOrder praised privation :: "'kind \<Rightarrow> bool"
  assumes "createdGood health"
    "\<forall> x. createdGood x \<longrightarrow> intrinsicallyGood x"
    "privation wound"
    "\<forall> x. privation x \<longrightarrow> \<not> intrinsicallyGood x"
    "inOrder wound"
    "\<forall> x. inOrder x \<longrightarrow> privation x \<longrightarrow> praised health"
  shows "(praised health \<and> health \<noteq> wound) \<and> (inOrder wound \<and> \<not> intrinsicallyGood wound)"
  using an_ordered_contrast_can_commend_a_good_without_making_the_evil_used_for_comparison_a_good_nature[where health=health and wound=wound and positiveCreatedGood=createdGood and goodInItself=intrinsicallyGood and orderedWith=inOrder and morePraised=praised and privation=privation] assms by metis

lemma the_speaker_who_praises_iniquity_is_distinct_from_the_speaker_who_condemns_it_while_affirming_natures_goodness:
  fixes human :: "'person"
    and nature iniquity :: "'kind"
    and goodNature defective wicked :: "'person \<Rightarrow> bool"
    and good evil :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and careful inverted :: "'speech"
    and callsGood callsEvil :: "'speech \<Rightarrow> 'kind \<Rightarrow> bool"
    and rebuked :: "'speech \<Rightarrow> bool"
  assumes "wicked human"
    "\<forall> x. wicked x \<longrightarrow> defective x"
    "\<forall> x. defective x \<longrightarrow> goodNature x"
    "\<forall> x. goodNature x \<longrightarrow> good x nature"
    "\<forall> x. wicked x \<longrightarrow> evil x iniquity"
    "\<forall> x r. good x r \<longrightarrow> \<not> evil x r"
    "\<forall> j. rebuked j \<longleftrightarrow> (\<exists> r. (callsGood j r \<and> evil human r) \<or> (callsEvil j r \<and> good human r))"
    "\<forall> r. callsGood careful r \<longleftrightarrow> r = nature"
    "\<forall> r. callsEvil careful r \<longleftrightarrow> r = iniquity"
    "callsGood inverted iniquity \<or> callsEvil inverted nature"
  shows "(\<not> rebuked careful \<and> rebuked inverted) \<and> careful \<noteq> inverted"
  using isaiahs_rebuke_applies_to_praising_the_fault_or_condemning_the_nature_while_the_qualified_twofold_judgment_escapes_it[where human=human and nature=nature and iniquity=iniquity and goodNature=goodNature and defective=defective and wicked=wicked and good=good and evil=evil and honest=careful and callsGood=callsGood and callsEvil=callsEvil and rebuked=rebuked] assms by metis

end
