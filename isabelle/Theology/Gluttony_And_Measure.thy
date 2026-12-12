theory Gluttony_And_Measure
  imports Fasting_And_Its_Ends
begin

lemma desire_for_food_can_be_present_without_the_disorder_named_gluttony:
  fixes wantsFood withinMeasure gluttonous :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "wantsFood appetite"
    "withinMeasure appetite"
    "\<forall> a. gluttonous a \<longrightarrow> \<not> withinMeasure a"
  shows "\<exists> a. wantsFood a \<and> \<not> gluttonous a"
  using assms by blast

lemma a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end:
  fixes exceedsMeasure abandonsDueEnd :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "exceedsMeasure desire"
    "\<not> abandonsDueEnd desire"
  shows "\<not> (\<forall> a. exceedsMeasure a \<longrightarrow> abandonsDueEnd a)"
  using assms by blast

lemma generating_further_faults_and_being_gravest_by_object_are_distinct:
  fixes occasionsOtherFaults gravestByObject :: "'a \<Rightarrow> bool"
    and gluttony :: "'a"
  assumes "occasionsOtherFaults gluttony"
    "\<not> gravestByObject gluttony"
  shows "\<not> (\<forall> a. occasionsOtherFaults a \<longrightarrow> gravestByObject a)"
  using assms by blast

lemma due_quantity_does_not_secure_every_other_dimension_of_eating:
  fixes properAmount untimely properInEveryRespect :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "properAmount act"
    "untimely act"
    "\<forall> a. properInEveryRespect a \<longrightarrow> \<not> untimely a"
  shows "\<not> (\<forall> a. properAmount a \<longrightarrow> properInEveryRespect a)"
  using assms by blast

lemma the_attraction_of_pleasure_can_make_an_end_motivate_other_faults:
  fixes promisesPleasure widelyDesired endOfOtherFaults :: "'e \<Rightarrow> bool"
    and excess :: "'e"
  assumes "promisesPleasure excess"
    "\<forall> e. promisesPleasure e \<longrightarrow> widelyDesired e"
    "\<forall> e. widelyDesired e \<longrightarrow> endOfOtherFaults e"
  shows "endOfOtherFaults excess"
  using assms by blast

lemma excessive_absorption_can_hinder_the_clarity_of_reason:
  fixes absorbedInExcess impairsAttention impedesReason :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "absorbedInExcess act"
    "\<forall> a. absorbedInExcess a \<longrightarrow> impairsAttention a"
    "\<forall> a. impairsAttention a \<longrightarrow> impedesReason a"
  shows "impedesReason act"
  using assms by blast

end
