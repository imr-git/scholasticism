theory Undeserved_Reproach_The_Witness_Of_Acts_And_Public_Opinion_Disputed
  imports The_Passion_Of_Shame_And_The_Habit_That_Prevents_Its_Occasion_Disputed
begin

lemma the_psalmists_undeserved_reproach_refutes_an_inference_from_public_disgrace_to_a_voluntary_fault:
  fixes blamed faithful culpable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "faithful act \<and> blamed act"
    "\<forall> a. faithful a \<longrightarrow> \<not> culpable a"
  shows "\<not> (\<forall> a. blamed a \<longrightarrow> culpable a)"
  using assms by blast

lemma a_persons_embarrassment_over_service_work_can_occur_without_any_fault_in_performing_it:
  fixes service feelsShame sinful :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "service work"
    "feelsShame work"
    "\<not> sinful work"
  shows "\<exists> a. service a \<and> feelsShame a \<and> \<not> sinful a"
  using assms by blast

lemma lukes_warning_about_being_ashamed_of_christ_distinguishes_the_object_of_felt_shame_from_a_morally_shameful_object:
  fixes good feelsShame morallyShameful :: "'a \<Rightarrow> bool"
    and profession :: "'a"
  assumes "feelsShame profession"
    "good profession"
    "\<forall> a. good a \<longrightarrow> \<not> morallyShameful a"
  shows "\<not> (\<forall> a. feelsShame a \<longrightarrow> morallyShameful a)"
  using assms by blast

lemma boasting_of_a_serious_fault_challenges_the_identification_of_felt_shame_with_gravity:
  fixes gravity shame :: "'a \<Rightarrow> nat"
    and boasted lesserWrong :: "'a"
  assumes "gravity lesserWrong < gravity boasted"
    "shame boasted < shame lesserWrong"
  shows "\<not> (\<forall> x y. gravity x < gravity y \<longrightarrow> shame x \<le> shame y)"
  using assms by (meson not_less)

lemma anticipating_reproach_for_a_deed_can_prevent_the_deed_that_would_have_reasonably_called_it_forth:
  fixes anticipatesBlame hardToControl avoidsAct :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "anticipatesBlame deed"
    "hardToControl deed"
    "\<forall> a. anticipatesBlame a \<longrightarrow> hardToControl a \<longrightarrow> avoidsAct a"
  shows "avoidsAct deed"
  by (rule fear_of_reproach_can_inhibit_an_act_otherwise_within_the_will[where act=deed and anticipatesReproach=anticipatesBlame and avoidsShamefulAct=avoidsAct and difficultToControlReproach=hardToControl]) (use assms in auto)+

lemma the_apostles_rejoicing_in_acts_five_supplies_an_instance_of_public_disgrace_without_the_shame_of_an_admitted_fault:
  fixes sufferedReproach rejoiced deservedReproach :: "'a \<Rightarrow> bool"
    and apostolicWitness :: "'a"
  assumes "sufferedReproach apostolicWitness \<and> rejoiced apostolicWitness"
    "\<not> deservedReproach apostolicWitness"
  shows "\<exists> a. sufferedReproach a \<and> rejoiced a \<and> \<not> deservedReproach a"
  using assms by blast

lemma a_socially_attributed_defect_can_explain_actual_reproach_without_making_it_deserved:
  fixes consideredDefect judgedByOthers culpable deservesBlame :: "'a \<Rightarrow> bool"
    and circumstance :: "'a"
  assumes "consideredDefect circumstance"
    "\<forall> a. consideredDefect a \<longrightarrow> judgedByOthers a"
    "\<not> culpable circumstance"
    "\<forall> a. deservesBlame a \<longrightarrow> culpable a"
  shows "judgedByOthers circumstance \<and> \<not> deservesBlame circumstance"
  using assms by blast

lemma fear_of_a_misreading_can_attach_to_a_virtuous_action_through_what_a_spectator_may_take_it_to_show:
  fixes virtuous takenAsVice suspectedPretense exposedToShame :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "virtuous deed"
    "takenAsVice deed \<or> suspectedPretense deed"
    "\<forall> a. takenAsVice a \<longrightarrow> exposedToShame a"
    "\<forall> a. suspectedPretense a \<longrightarrow> exposedToShame a"
  shows "virtuous deed \<and> exposedToShame deed"
  using assms by blast

lemma difference_in_gravity_and_difference_in_observed_disgrace_need_not_coincide: "\<exists>(guilt::bool \<Rightarrow> nat) (infamy::bool \<Rightarrow> nat). guilt False < guilt True \<and> infamy True < infamy False"
  by (rule gregory_can_ascribe_greater_infamy_and_lesser_guilt_to_the_same_fault_when_the_two_judgments_answer_different_questions)

end
