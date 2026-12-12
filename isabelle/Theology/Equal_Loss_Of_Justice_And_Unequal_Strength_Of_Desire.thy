theory Equal_Loss_Of_Justice_And_Unequal_Strength_Of_Desire
  imports The_Liability_Of_Concupiscence_And_The_Order_Of_The_Powers
begin

lemma unequal_readiness_for_an_act_implies_an_unequal_original_defect_only_if_readiness_is_a_measure_of_that_defect:
  fixes one other :: "'p"
    and readiness defect :: "'p \<Rightarrow> 'g"
  assumes "readiness one \<noteq> readiness other"
    "\<forall> p q. defect p = defect q \<longrightarrow> readiness p = readiness q"
  shows "defect one \<noteq> defect other"
  using assms by blast

lemma unequal_natural_dispositions_can_produce_unequal_readiness_after_the_common_restraint_has_been_lost_to_the_same_extent:
  fixes one other :: "'p"
    and strength readiness :: "'p \<Rightarrow> 'g"
    and loss :: "'p \<Rightarrow> 'c"
  assumes "strength one \<noteq> strength other"
    "loss one = loss other"
    "\<forall> p. readiness p = strength p"
  shows "(loss one = loss other \<and> readiness one \<noteq> readiness other) \<and> \<not> (\<forall> p q. loss p = loss q \<longrightarrow> strength p = strength q)"
proof -
 note r = equality_of_outcome_in_the_infant_cases_does_not_imply_equal_natural_gifts[where one=one and two=other and talent=strength and outcome=loss, OF assms(1,2)]
 from r assms show ?thesis by metis
qed

lemma the_fact_that_some_disordered_dispositions_admit_degrees_extends_to_the_original_defect_only_by_a_generalization_about_their_causes:
  fixes illness original :: "'d"
    and disorder gradable :: "'d \<Rightarrow> bool"
  assumes "disorder illness \<and> gradable illness"
    "disorder original"
    "\<forall> d e. disorder d \<longrightarrow> gradable d \<longrightarrow> disorder e \<longrightarrow> gradable e"
  shows "gradable original"
  using assms by blast

lemma the_same_medieval_diagnostic_kind_of_fever_is_consistent_with_unequal_causal_severity_whereas_the_cause_at_issue_in_original_loss_is_equal:
  fixes feverA feverB childA childB :: "'c"
    and strength :: "'c \<Rightarrow> 'g"
    and sameKind :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "sameKind feverA feverB"
    "strength feverA \<noteq> strength feverB"
    "sameKind childA childB"
    "strength childA = strength childB"
  shows "(\<exists> a b. sameKind a b \<and> strength a \<noteq> strength b) \<and> (\<exists> a b. sameKind a b \<and> strength a = strength b) \<and> \<not> (\<forall> a b. sameKind a b \<longrightarrow> strength a \<noteq> strength b)"
  using assms by metis

lemma different_degrees_of_parental_desire_transfer_to_the_inherited_condition_only_if_the_transmission_preserves_the_difference_of_actual_desire:
  fixes one other :: "'p"
    and actual inherited :: "'p \<Rightarrow> 'g"
  assumes "actual one \<noteq> actual other"
    "\<forall> p q. actual p \<noteq> actual q \<longrightarrow> inherited p \<noteq> inherited q"
  shows "inherited one \<noteq> inherited other"
  using assms by blast

lemma the_stipulated_absence_of_any_disordered_feeling_in_an_act_of_generation_does_not_remove_the_habitual_condition_on_aquinas_account:
  fixes parent :: "'p"
    and lacksBond feelsDisorder transmits :: "'p \<Rightarrow> bool"
  assumes "lacksBond parent"
    "\<not> feelsDisorder parent"
    "\<forall> p. lacksBond p \<longrightarrow> transmits p"
  shows "(transmits parent \<and> \<not> feelsDisorder parent) \<and> \<not> (\<forall> p. transmits p \<longrightarrow> feelsDisorder p)"
  using assms by blast

lemma the_counterauthority_requires_the_fault_considered_as_a_condition_of_the_common_nature_to_follow_the_same_measure_as_that_nature:
  fixes one other :: "'p"
    and nature :: "'p \<Rightarrow> 'n"
    and measure :: "'n \<Rightarrow> 'g"
    and condition :: "'p \<Rightarrow> 'g"
  assumes "nature one = nature other"
    "\<forall> p. condition p = measure (nature p)"
  shows "condition one = condition other"
  using assms by metis

lemma complete_privation_and_reference_to_the_same_first_source_make_the_two_respects_of_the_inherited_condition_equal:
  fixes one other :: "'p"
    and remaining :: "'p \<Rightarrow> 'g"
    and noneLeft :: "'g"
    and deprived :: "'p \<Rightarrow> bool"
    and origin :: "'p \<Rightarrow> 'o"
    and adam :: "'o"
  assumes "deprived one"
    "deprived other"
    "\<forall> p. deprived p \<longrightarrow> remaining p = noneLeft"
    "origin one = adam \<and> origin other = adam"
  shows "(remaining one = remaining other \<and> origin one = origin other) \<and> \<not> (remaining one \<noteq> remaining other \<or> origin one \<noteq> origin other)"
proof -
 note r = a_whole_privation_gives_no_unequal_remainders[where remaining=remaining and noneLeft=noneLeft and whollyDeprived=deprived and a=one and b=other, OF assms(1-3)]
 from r assms(4) show ?thesis by metis
qed

end
