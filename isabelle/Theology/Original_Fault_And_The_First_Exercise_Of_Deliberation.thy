theory Original_Fault_And_The_First_Exercise_Of_Deliberation
  imports The_First_Movement_And_The_Condemnation_Named_In_Romans
begin

lemma a_never_absent_prior_disposition_would_supply_an_earlier_lesser_fault_only_if_disposition_in_this_case_were_necessary:
  fixes decisive :: "'t"
    and original lesser mortal :: "'t \<Rightarrow> bool"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "\<forall> t. before t decisive \<longrightarrow> original t"
    "\<exists> t. before t decisive \<and> lesser t \<and> \<not> mortal t"
  shows "\<exists> t. original t \<and> lesser t \<and> \<not> mortal t"
  using assms by blast

lemma a_disposition_that_sometimes_precedes_an_effect_does_not_establish_a_necessary_antecedent_for_every_instance:
  fixes first other :: "'p"
    and exerted fever :: "'p \<Rightarrow> bool"
  assumes "exerted first \<and> fever first"
    "fever other \<and> \<not> exerted other"
  shows "(\<exists> p. exerted p \<and> fever p) \<and> \<not> (\<forall> p. fever p \<longrightarrow> exerted p)"
  using assms by blast

lemma two_distinct_grave_choices_can_be_independent_without_settling_when_a_person_first_becomes_capable_of_any_lesser_choice:
  fixes agent :: "'p"
    and firstWrong secondWrong :: "'p \<Rightarrow> bool"
  assumes "firstWrong agent \<and> \<not> secondWrong agent"
  shows "\<not> (\<forall> p. firstWrong p \<longrightarrow> secondWrong p)"
  using assms by blast

lemma inability_to_exercise_reason_excludes_an_imputable_lesser_act_even_when_its_kind_differs_from_every_grave_act:
  fixes child :: "'p"
    and reason lesserPersonal inherited :: "'p \<Rightarrow> bool"
  assumes "\<not> reason child"
    "\<forall> p. lesserPersonal p \<longrightarrow> reason p"
    "inherited child"
  shows "(inherited child \<and> \<not> lesserPersonal child) \<and> \<not> (\<forall> p. inherited p \<longrightarrow> lesserPersonal p)"
  using assms by blast

lemma the_short_interval_proposed_in_the_objection_requires_the_absence_of_omission_as_well_as_absence_of_other_grave_choices:
  fixes interval :: "'t"
    and positiveMortal omission lesser original :: "'t \<Rightarrow> bool"
  assumes "\<not> positiveMortal interval"
    "\<not> omission interval"
    "lesser interval \<and> original interval"
  shows "(lesser interval \<and> original interval) \<and> \<not> (positiveMortal interval \<or> omission interval)"
  using assms by blast

lemma the_first_due_act_of_conversion_is_subject_to_an_affirmative_precept_at_the_time_discretion_makes_it_possible:
  fixes first :: "'t"
    and capable due turns omission otherGrave :: "'t \<Rightarrow> bool"
  assumes "capable first"
    "\<forall> t. capable t \<longrightarrow> due t"
    "\<not> turns first"
    "\<forall> t. due t \<longrightarrow> \<not> turns t \<longrightarrow> omission t"
    "\<not> otherGrave first"
  shows "(omission first \<and> \<not> otherGrave first) \<and> \<not> (\<forall> t. \<not> otherGrave t \<longrightarrow> \<not> omission t)"
  using assms by blast

lemma the_two_destinations_in_the_counterargument_leave_no_place_for_the_proposed_mixed_case_under_the_assumed_penal_descriptions:
  fixes person :: "'p"
    and firstPlace secondPlace sensible grave :: "'p \<Rightarrow> bool"
  assumes "firstPlace person \<or> secondPlace person"
    "\<forall> p. firstPlace p \<longrightarrow> \<not> sensible p"
    "\<forall> p. secondPlace p \<longrightarrow> grave p"
  shows "\<not> (sensible person \<and> \<not> grave person)"
  using assms by blast

lemma combining_the_two_ages_with_the_first_deliberation_and_grace_excludes_an_original_and_venial_only_case_on_aquinass_premises:
  fixes person :: "'p"
    and capable lesser directed omission original remitted mortal :: "'p \<Rightarrow> bool"
  assumes "\<not> capable person \<or> capable person"
    "\<forall> p. \<not> capable p \<longrightarrow> \<not> lesser p"
    "\<forall> p. capable p \<longrightarrow> directed p \<or> omission p"
    "\<forall> p. omission p \<longrightarrow> mortal p"
    "\<forall> p. directed p \<longrightarrow> remitted p"
    "\<forall> p. remitted p \<longrightarrow> \<not> original p"
  shows "\<not> (lesser person \<and> original person \<and> \<not> mortal person)"
proof -
 have mature: "capable person \<Longrightarrow> \<not> (original person \<and> \<not> mortal person)"
 proof -
  assume c: "capable person"
  have d: "directed person \<or> mortal person" using c assms(3,4) by blast
  show "\<not> (original person \<and> \<not> mortal person)" by (rule first_deliberation_leaves_no_case_of_venial_and_original_fault_alone[where directed=directed and remitted=remitted and mortal=mortal and original=original and a=person, OF d assms(5,6)])
 qed
 from mature assms(1,2) show ?thesis by blast
qed

end
