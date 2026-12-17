theory Gift_Of_Fortitude
  imports Failures_Of_Persistence
begin

lemma the_gift_of_fortitude_adds_confidence_in_the_ultimate_end:
  fixes movedTowardEternalLife trustsUltimateHelp freeOfContraryFear :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "movedTowardEternalLife person"
    "\<forall> p. movedTowardEternalLife p \<longrightarrow> trustsUltimateHelp p"
    "\<forall> p. trustsUltimateHelp p \<longrightarrow> freeOfContraryFear p"
  shows "freeOfContraryFear person"
  using assms by blast

lemma hungering_for_justice_exemplifies_the_arduousness_associated_with_fortitude:
  fixes hungersForJustice desiresRightWorkIntensely arduous :: "'a \<Rightarrow> bool"
    and disposition :: "'a"
  assumes "hungersForJustice disposition"
    "\<forall> a. hungersForJustice a \<longrightarrow> desiresRightWorkIntensely a"
    "\<forall> a. desiresRightWorkIntensely a \<longrightarrow> arduous a"
  shows "arduous disposition"
  using assms by blast

end
