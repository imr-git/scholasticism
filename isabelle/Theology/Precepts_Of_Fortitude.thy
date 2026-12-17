theory Precepts_Of_Fortitude
  imports Gift_Of_Fortitude
begin

lemma the_end_of_a_law_specifies_the_end_of_its_precepts_of_courage:
  fixes legislativeEnd endPrescribedForCourage :: "'l \<Rightarrow> 'e"
    and divine civil :: "'l"
  assumes "\<forall> l. endPrescribedForCourage l = legislativeEnd l"
    "legislativeEnd divine \<noteq> legislativeEnd civil"
  shows "endPrescribedForCourage divine \<noteq> endPrescribedForCourage civil"
  using assms by metis

lemma completeness_of_instruction_extends_to_acts_of_allied_virtues:
  fixes neededForRightLiving instructed alliedVirtueAct :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "alliedVirtueAct act"
    "neededForRightLiving act"
    "\<forall> a. neededForRightLiving a \<longrightarrow> instructed a"
  shows "\<exists> a. alliedVirtueAct a \<and> instructed a"
  using assms by blast

end
