theory Aquinas_TheGoodSubjectAndTheGoodOfWhichItIsDeprived
  imports Aquinas_ActualDefectsAndTheOrderThatPermitsThem Lombard_First_Evil_And_Privation_Arguments
begin

lemma excluding_a_defect_from_every_existing_bearer_would_exclude_its_inhering_in_any_good_bearer:
  fixes defect :: "'kind"
    and good existing :: "'person \<Rightarrow> bool"
    and inSubject :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. good p \<longrightarrow> existing p"
    "\<forall> p. existing p \<longrightarrow> \<not> inSubject defect p"
  shows "\<not> (\<exists> p. good p \<and> inSubject defect p)"
  using assms by blast

lemma what_is_not_a_positive_being_can_still_require_an_existing_subject_if_it_is_a_privation:
  fixes blindness :: "'kind"
    and positive needsSubject :: "'kind \<Rightarrow> bool"
  assumes "\<not> positive blindness"
    "needsSubject blindness"
  shows "\<not> (\<forall> x. \<not> positive x \<longrightarrow> \<not> needsSubject x) \<and> (\<exists> x. needsSubject x \<and> \<not> positive x)"
  using assms by blast

lemma one_contrary_cannot_bear_its_opposite_while_a_third_subject_can_bear_the_loss_of_either:
  fixes animal sight :: "'kind"
    and bearsLoss :: "'kind \<Rightarrow> bool"
  assumes "bearsLoss animal"
    "\<not> bearsLoss sight"
  shows "animal \<noteq> sight \<and> \<not> (\<forall> x. bearsLoss x \<longrightarrow> x = sight)"
  using assms by metis

lemma a_reversal_of_moral_names_requires_opposite_predications_under_the_same_respect:
  fixes nature act :: "'kind"
    and praised blamed :: "'kind \<Rightarrow> bool"
  assumes "praised nature \<and> blamed act"
    "\<not> blamed nature"
  shows "(praised nature \<and> blamed act) \<and> nature \<noteq> act"
  using assms by metis

lemma the_wicked_person_supplies_a_case_in_which_the_fault_presupposes_the_good_nature_that_bears_it:
  fixes human :: "'person"
    and goodNature defective wicked :: "'person \<Rightarrow> bool"
  assumes "wicked human"
    "\<forall> p. wicked p \<longrightarrow> defective p"
    "\<forall> p. defective p \<longrightarrow> goodNature p"
  shows "(\<exists> p. goodNature p \<and> defective p \<and> wicked p) \<and> \<not> (\<forall> p. wicked p \<longrightarrow> \<not> goodNature p)"
  using a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked[where human=human and goodNature=goodNature and defective=defective and wicked=wicked] assms by blast

lemma the_missing_speed_of_a_gazelle_does_not_make_a_human_defective_in_that_respect:
  fixes human :: "'person"
    and speed :: "'kind"
    and due has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and defectiveInSpeed :: "'person \<Rightarrow> bool"
  assumes "\<not> has human speed"
    "\<not> due human speed"
    "\<forall> p. defectiveInSpeed p \<longrightarrow> due p speed \<and> \<not> has p speed"
  shows "(\<not> has human speed \<and> \<not> defectiveInSpeed human) \<and> \<not> (\<forall> p. \<not> has p speed \<longrightarrow> defectiveInSpeed p)"
  proof -
    have req: "\<forall>p. defectiveInSpeed p \<longrightarrow> (\<exists>g. (g = speed \<and> due p speed) \<and> \<not> has p g)" using assms by blast
    have no: "\<not> defectiveInSpeed human" using corruption_requires_a_good_of_the_subject[where corrupt=defectiveInSpeed and naturallyDue="\<lambda>p g. g = speed \<and> due p speed" and lost="\<lambda>p g. \<not> has p g"] req assms by blast
    show ?thesis using no assms by blast
  qed

lemma the_subject_that_can_receive_light_is_good_as_a_capacity_even_when_it_is_dark:
  fixes body :: "'person"
    and light :: "'kind"
    and capable present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfection :: "'kind \<Rightarrow> bool"
    and goodCapacity :: "'person \<Rightarrow> bool"
  assumes "capable body light"
    "\<not> present body light"
    "perfection light"
    "\<forall> p f. capable p f \<longrightarrow> perfection f \<longrightarrow> goodCapacity p"
  shows "(goodCapacity body \<and> \<not> present body light) \<and> \<not> (\<forall> p. goodCapacity p \<longrightarrow> present p light)"
  using assms by blast

lemma inhering_as_a_loss_does_not_make_that_loss_a_constituent_or_natural_property_of_the_bearer:
  fixes body :: "'person"
    and defect :: "'kind"
    and attributed constituent naturalProperty :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "attributed defect body"
    "\<not> constituent defect body \<and> \<not> naturalProperty defect body"
  shows "attributed defect body \<and> \<not> (\<forall> f p. attributed f p \<longrightarrow> constituent f p \<or> naturalProperty f p)"
  using assms by blast

lemma privation_is_a_negation_with_an_existing_subject_and_a_due_attribute:
  fixes candidate :: "'person"
    and existsInWorld due sees blind :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. blind p \<longleftrightarrow> existsInWorld p \<and> due p \<and> \<not> sees p"
    "\<not> existsInWorld candidate \<and> \<not> sees candidate"
  shows "(\<forall> p. blind p \<longrightarrow> existsInWorld p) \<and> \<not> (\<forall> p. \<not> sees p \<longrightarrow> blind p)"
  using assms by blast

lemma one_retained_good_and_the_privative_loss_of_another_do_not_combine_opposites_in_the_same_respect:
  fixes animal :: "'person"
    and nature sight :: "'kind"
    and has due :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "has animal nature"
    "due animal sight \<and> \<not> has animal sight"
  shows "(nature \<noteq> sight \<and> has animal nature) \<and> \<not> (has animal sight \<and> \<not> has animal sight)"
  using assms by metis

lemma calling_a_person_good_by_nature_and_bad_by_fault_does_not_call_the_nature_bad_as_nature:
  fixes person :: "'person"
    and nature fault :: "'kind"
    and goodIn badIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "goodIn person nature"
    "badIn person fault"
    "\<forall> p r. goodIn p r \<longrightarrow> \<not> badIn p r"
  shows "(goodIn person nature \<and> badIn person fault) \<and> (nature \<noteq> fault \<and> \<not> badIn person nature)"
  using assms by metis

end
