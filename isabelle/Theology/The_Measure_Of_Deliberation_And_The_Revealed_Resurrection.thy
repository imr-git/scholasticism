theory The_Measure_Of_Deliberation_And_The_Revealed_Resurrection
  imports Delight_In_The_Thought_And_Delight_In_The_Act_Thought_Of
begin

lemma the_eternal_object_of_higher_reason_makes_every_fault_mortal_only_if_every_failure_of_its_direction_is_an_aversion_from_that_object:
  fixes decision :: "'a"
    and higherFault turnsAway mortal :: "'a \<Rightarrow> bool"
  assumes "higherFault decision"
    "\<forall> a. higherFault a \<longrightarrow> turnsAway a"
    "\<forall> a. turnsAway a \<longrightarrow> mortal a"
  shows "mortal decision"
  using assms by blast

lemma the_heart_analogy_yields_a_universal_mortal_classification_only_if_every_disorder_touching_a_principle_destroys_that_principle:
  fixes event :: "'a"
    and touchesPrinciple destroysPrinciple mortal :: "'a \<Rightarrow> bool"
  assumes "touchesPrinciple event"
    "\<forall> a. touchesPrinciple a \<longrightarrow> destroysPrinciple a"
    "\<forall> a. destroysPrinciple a \<longrightarrow> mortal a"
  shows "mortal event"
  using assms by blast

lemma a_disorder_in_activity_around_a_principle_can_coexist_with_preservation_of_the_principle_itself:
  fixes secondary destructive :: "'a"
    and affectsOrder preservesPrinciple mortal :: "'a \<Rightarrow> bool"
  assumes "affectsOrder secondary \<and> preservesPrinciple secondary"
    "affectsOrder destructive \<and> mortal destructive"
    "\<forall> a. mortal a \<longrightarrow> \<not> preservesPrinciple a"
  shows "((affectsOrder secondary \<and> \<not> mortal secondary) \<and> (affectsOrder destructive \<and> mortal destructive)) \<and> \<not> (\<forall> a. affectsOrder a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_inference_to_contempt_for_every_deliberate_minor_wrong_requires_an_unqualified_identification_of_deliberation_and_contempt:
  fixes choice :: "'a"
    and deliberates contempt mortal :: "'a \<Rightarrow> bool"
  assumes "deliberates choice"
    "\<forall> a. deliberates a \<longrightarrow> contempt a"
    "\<forall> a. contempt a \<longrightarrow> mortal a"
  shows "mortal choice"
  using assms by blast

lemma deliberating_about_an_imperfect_choice_does_not_itself_show_contempt_for_divine_law:
  fixes choice :: "'a"
    and deliberates contraryToLaw contempt :: "'a \<Rightarrow> bool"
  assumes "deliberates choice \<and> \<not> contraryToLaw choice"
    "\<forall> a. contempt a \<longrightarrow> contraryToLaw a"
  shows "(deliberates choice \<and> \<not> contempt choice) \<and> \<not> (\<forall> a. deliberates a \<longrightarrow> contempt a)"
  using assms by blast

lemma consent_to_a_venial_act_supplies_an_instance_of_venial_fault_in_the_higher_rational_office:
  fixes choice :: "'a"
    and consents venialObject higher venial :: "'a \<Rightarrow> bool"
  assumes "consents choice \<and> venialObject choice"
    "\<forall> a. consents a \<longrightarrow> higher a"
    "\<forall> a. consents a \<longrightarrow> venialObject a \<longrightarrow> venial a"
  shows "\<exists> a. higher a \<and> venial a"
  using assms by blast

lemma higher_reasons_deliberate_consent_can_retain_the_last_end_when_its_object_is_disordered_without_being_contrary_to_that_end:
  fixes choice :: "'a"
    and consents retainsEnd mortal higher :: "'a \<Rightarrow> bool"
  assumes "higher choice"
    "consents choice"
    "retainsEnd choice"
    "\<forall> a. mortal a \<longrightarrow> \<not> retainsEnd a"
  shows "(higher choice \<and> consents choice \<and> \<not> mortal choice) \<and> \<not> (\<forall> a. higher a \<longrightarrow> consents a \<longrightarrow> mortal a)"
proof -
  note r = higher_deliberation_does_not_change_a_venial_object_into_aversion[where consent=consents and retainsEnd=retainsEnd and mortal=mortal and a=choice, OF assms(2-4)]
  from r assms(1) show ?thesis by blast
qed

lemma a_defect_regarding_the_eternal_object_would_always_be_mortal_if_specific_matter_exhausted_the_conditions_for_actual_mortality:
  fixes sudden :: "'a"
    and aboutDivine wrong graveMatter actuallyMortal :: "'a \<Rightarrow> bool"
  assumes "aboutDivine sudden \<and> wrong sudden"
    "\<forall> a. aboutDivine a \<longrightarrow> wrong a \<longrightarrow> graveMatter a"
    "\<forall> a. graveMatter a \<longrightarrow> actuallyMortal a"
  shows "actuallyMortal sudden"
  using assms by blast

lemma grave_matter_and_the_incompleteness_of_a_sudden_movement_can_coincide_without_the_actual_guilt_of_deliberate_refusal:
  fixes sudden :: "'a"
    and graveMatter deliberate mortal :: "'a \<Rightarrow> bool"
  assumes "graveMatter sudden"
    "\<not> deliberate sudden"
    "\<forall> a. mortal a \<longrightarrow> deliberate a"
  shows "(graveMatter sudden \<and> \<not> mortal sudden) \<and> \<not> (\<forall> a. graveMatter a \<longrightarrow> mortal a)"
proof -
  note r = a_sudden_movement_differs_from_deliberate_incredulity[where graveMatter=graveMatter and deliberate=deliberate and mortal=mortal and suggestion=sudden, OF assms(1-3)]
  from r show ?thesis by blast
qed

lemma the_objection_makes_every_disordered_act_of_higher_reason_mortal_by_treating_every_act_of_that_faculty_as_deliberation:
  fixes movement :: "'a"
    and belongsToReason wrong deliberates mortal :: "'a \<Rightarrow> bool"
  assumes "belongsToReason movement \<and> wrong movement"
    "\<forall> a. belongsToReason a \<longrightarrow> deliberates a"
    "\<forall> a. wrong a \<longrightarrow> deliberates a \<longrightarrow> mortal a"
  shows "mortal movement"
  using assms by blast

lemma forming_the_propositions_from_which_reason_argues_is_an_act_of_reason_without_being_that_syllogistic_inference:
  fixes apprehension inference :: "'a"
    and reasons syllogizes :: "'a \<Rightarrow> bool"
  assumes "reasons apprehension \<and> \<not> syllogizes apprehension"
    "reasons inference \<and> syllogizes inference"
  shows "(reasons apprehension \<and> reasons inference) \<and> \<not> (\<forall> a. reasons a \<longrightarrow> syllogizes a)"
  using assms by blast

lemma the_absence_of_a_higher_object_would_block_a_higher_consideration_only_if_every_difference_of_consideration_required_two_different_objects:
  fixes first later :: "'r"
    and objectOf :: "'r \<Rightarrow> 'o"
    and higher :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "objectOf first = objectOf later"
    "\<forall> x y. higher x y \<longrightarrow> objectOf x \<noteq> objectOf y"
  shows "\<not> higher first later"
  using assms by blast

lemma the_same_truth_about_god_can_be_considered_as_naturally_knowable_and_as_believed_on_divine_revelation:
  fixes natural revealed :: "'r"
    and god :: "'o"
    and objectOf :: "'r \<Rightarrow> 'o"
    and warrantedByRevelation :: "'r \<Rightarrow> bool"
  assumes "objectOf natural = god \<and> objectOf revealed = god"
    "\<not> warrantedByRevelation natural \<and> warrantedByRevelation revealed"
  shows "(objectOf natural = objectOf revealed \<and> natural \<noteq> revealed) \<and> \<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> warrantedByRevelation y \<longrightarrow> warrantedByRevelation x)"
  using assms by metis

lemma the_brief_movement_of_unbelief_is_a_case_in_higher_reason_without_being_an_explicit_deliberate_rejection_of_faith:
  fixes movement :: "'a"
    and suddenUnbelief belongsToHigher venial :: "'a \<Rightarrow> bool"
  assumes "suddenUnbelief movement"
    "\<forall> a. suddenUnbelief a \<longrightarrow> belongsToHigher a"
    "\<forall> a. suddenUnbelief a \<longrightarrow> venial a"
  shows "\<exists> a. belongsToHigher a \<and> venial a"
  using assms by blast

lemma a_sudden_resistance_to_the_resurrection_viewed_as_beyond_natural_power_and_a_deliberate_refusal_after_considering_revelation_can_concern_the_same_proposition:
  fixes sudden persistent :: "'a"
    and resurrection :: "'o"
    and topic :: "'a \<Rightarrow> 'o"
    and deliberate rejectsAsRevealed mortal :: "'a \<Rightarrow> bool"
  assumes "topic sudden = resurrection \<and> topic persistent = resurrection"
    "\<not> deliberate sudden"
    "deliberate persistent \<and> rejectsAsRevealed persistent"
    "\<forall> a. mortal a \<longrightarrow> deliberate a"
    "\<forall> a. deliberate a \<longrightarrow> rejectsAsRevealed a \<longrightarrow> mortal a"
  shows "(topic sudden = topic persistent \<and> \<not> mortal sudden \<and> mortal persistent) \<and> \<not> (\<forall> x y. topic x = topic y \<longrightarrow> mortal y \<longrightarrow> mortal x)"
  using assms by metis

end
