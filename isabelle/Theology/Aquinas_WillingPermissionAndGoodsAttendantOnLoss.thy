theory Aquinas_WillingPermissionAndGoodsAttendantOnLoss
  imports Aquinas_ConditionalNecessityAndTheModeOfAnEffect
begin

lemma calling_the_occurrence_of_a_fault_good_supplies_the_objection_with_a_willed_object_only_under_that_description:
  fixes fault occurrence :: "'kind"
    and good willed :: "'kind \<Rightarrow> bool"
  assumes "good occurrence"
    "\<forall> x. good x \<longrightarrow> willed x"
    "willed occurrence \<longrightarrow> willed fault"
  shows "willed fault"
  using assms by auto

lemma the_objection_from_the_beauty_of_the_whole_needs_a_rule_transferring_a_willed_order_to_each_associated_fault:
  fixes fault orderOfWhole :: "'kind"
    and contributesTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and willed :: "'kind \<Rightarrow> bool"
  assumes "contributesTo fault orderOfWhole"
    "willed orderOfWhole"
    "\<forall> x y. contributesTo x y \<longrightarrow> willed y \<longrightarrow> willed x"
  shows "willed fault"
  using assms by auto

lemma an_actual_fault_rules_out_effective_prevention_but_yields_positive_willing_only_with_the_missing_disjunction:
  fixes fault :: "'kind"
    and occurs willsOccurrence willsAbsence :: "'kind \<Rightarrow> bool"
  assumes "occurs fault"
    "\<forall> x. willsAbsence x \<longrightarrow> \<not> occurs x"
  shows "\<not> willsAbsence fault \<and> ((willsOccurrence fault \<or> willsAbsence fault) \<longleftrightarrow> willsOccurrence fault)"
  using the_first_schools_inference_to_willing_an_actual_evil_requires_an_exhaustive_disjunction_of_volitions[where fault=fault and occurs=occurs and willsOccurrence=willsOccurrence and willsAbsence=willsAbsence, OF assms] .

lemma augustines_comparison_with_a_wise_agent_excludes_willing_a_persons_fault_as_its_author:
  fixes wise god :: "'person"
    and fall :: "'kind"
    and causes willsAsAuthor :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> causes wise fall"
    "causes god fall \<longrightarrow> causes wise fall"
    "\<forall> p e. willsAsAuthor p e \<longleftrightarrow> causes p e"
  shows "\<not> causes god fall \<and> \<not> willsAsAuthor god fall"
  using the_argument_from_the_wise_person_excludes_divine_authorship_of_a_persons_moral_deterioration[where wise=wise and god=god and fall=fall and causes=causes and willsAsAuthor=willsAsAuthor, OF assms] .

lemma the_natural_agent_the_lion_and_the_wrongdoer_seek_goods_under_descriptions_that_can_carry_a_loss:
  fixes evilAsSuch goodAspect chosen :: "'kind \<Rightarrow> bool"
    and accompanies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. chosen x \<longrightarrow> goodAspect x"
    "\<forall> x. evilAsSuch x \<longrightarrow> \<not> goodAspect x"
    "\<exists> g l. chosen g \<and> accompanies l g"
  shows "(\<forall> x. evilAsSuch x \<longrightarrow> \<not> chosen x) \<and> (\<exists> g l. goodAspect g \<and> accompanies l g)"
  using evil_as_such_and_an_accompanying_loss[where evilAsSuch=evilAsSuch and goodAspect=goodAspect and chosen=chosen and accompanies=accompanies, OF assms] .

lemma a_fault_deviating_from_the_supreme_good_cannot_be_willed_even_incidentally_on_the_preference_principle:
  fixes divineGood fault :: "'kind"
    and preferred :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and incidentallyChosen :: "'kind \<Rightarrow> bool"
  assumes "incidentallyChosen fault \<longrightarrow> (\<exists> other. preferred other divineGood)"
    "\<forall> x. \<not> preferred x divineGood"
  shows "\<not> incidentallyChosen fault"
  using assms by auto

lemma justice_and_the_continuation_of_natural_order_can_be_willed_with_attendant_penalty_or_corruption:
  fixes justice natureOrder penalty corruption :: "'kind"
    and intended :: "'kind \<Rightarrow> bool"
    and attachedTo acceptedFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intended justice \<and> intended natureOrder"
    "attachedTo penalty justice \<and> attachedTo corruption natureOrder"
    "\<forall> x y. attachedTo x y \<longrightarrow> intended y \<longrightarrow> acceptedFor x y"
  shows "acceptedFor penalty justice \<and> acceptedFor corruption natureOrder"
  using assms by auto

lemma the_patience_of_martyrs_can_be_a_good_fruit_of_persecution_without_conferring_goodness_on_the_persecution:
  fixes persecution :: "'person"
    and patience :: "'kind"
    and occasions :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodFruit :: "'kind \<Rightarrow> bool"
    and goodInItself :: "'person \<Rightarrow> bool"
  assumes "occasions persecution patience"
    "goodFruit patience"
    "\<not> goodInItself persecution"
  shows "(\<exists> fruit. occasions persecution fruit \<and> goodFruit fruit) \<and> \<not> goodInItself persecution"
  using a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself[where fault=persecution and fruit=patience and occasions=occasions and goodFruit=goodFruit and goodInItself=goodInItself, OF assms] .

lemma the_productive_good_in_a_process_of_generation_does_not_belong_to_evil_as_destructive:
  fixes destructive formative :: "'kind"
    and generates destroys :: "'kind \<Rightarrow> bool"
  assumes "destroys destructive \<and> \<not> generates destructive"
    "generates formative"
  shows "destructive \<noteq> formative \<and> \<not> (\<forall> x. destroys x \<longrightarrow> generates x)"
  using assms by auto

lemma permitting_a_fault_is_compatible_with_neither_willing_it_as_author_nor_willing_its_nonoccurrence:
  fixes fault :: "'kind"
    and occurs willsOccurrence willsAbsence authors permits :: "'kind \<Rightarrow> bool"
  assumes "occurs fault"
    "\<not> authors fault"
    "\<forall> e. willsOccurrence e \<longrightarrow> authors e"
    "\<forall> e. willsAbsence e \<longrightarrow> \<not> occurs e"
    "permits fault"
  shows "(permits fault \<and> occurs fault) \<and> \<not> (willsOccurrence fault \<or> willsAbsence fault)"
  using the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated[where fault=fault and occurs=occurs and willsOccurrence=willsOccurrence and willsAbsence=willsAbsence and authors=authors and permits=permits, OF assms] .

end
