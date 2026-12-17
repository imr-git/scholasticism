theory Aquinas_ChangingEffectsAndAnUnchangingIntention
  imports Aquinas_UniversalCausalityAndTheScopeOfSalvation
begin

lemma a_literal_attribution_of_regret_to_god_would_entail_a_reversal_if_all_regret_revised_its_intention:
  fixes god :: "'kind"
    and calledRegretful internallyRegrets changesIntention :: "'kind \<Rightarrow> bool"
  assumes "calledRegretful god"
    "\<forall> p. calledRegretful p \<longrightarrow> internallyRegrets p"
    "\<forall> p. internallyRegrets p \<longrightarrow> changesIntention p"
  shows "changesIntention god"
  using assms by auto

lemma the_threat_to_a_nation_and_its_repentance_imply_a_change_of_intention_only_on_an_unconditional_reading:
  fixes nation :: "'kind"
    and threatened repents destroyedFirstIntention sparedLater :: "'kind \<Rightarrow> bool"
  assumes "threatened nation \<and> repents nation"
    "\<forall> p. threatened p \<longrightarrow> destroyedFirstIntention p"
    "\<forall> p. repents p \<longrightarrow> sparedLater p"
  shows "destroyedFirstIntention nation \<and> sparedLater nation"
  using assms by auto

lemma opposite_ordinances_at_different_dates_refute_only_an_unchanging_content_without_dates:
  fixes before after :: "'kind"
    and requiresObservance :: "'kind \<Rightarrow> bool"
  assumes "requiresObservance before"
    "\<not> requiresObservance after"
  shows "\<not> (\<forall> t v. requiresObservance t \<longleftrightarrow> requiresObservance v)"
  using assms by auto

lemma a_spatial_analogy_transfers_mutability_to_choice_only_if_opposite_possibilities_are_successive_states:
  fixes actual alternative :: "'kind"
    and chooses :: "'kind \<Rightarrow> bool"
    and changes :: "bool"
  assumes "chooses actual \<and> \<not> chooses alternative"
    "(\<exists> a b. chooses a \<and> \<not> chooses b) \<longrightarrow> changes"
  shows "changes"
  using assms by auto

lemma balaams_answer_to_balak_denies_that_the_blessing_can_be_reversed_at_a_human_request:
  fixes israel :: "'kind"
    and blessed blessingMaintained convertedToCurse :: "'kind \<Rightarrow> bool"
  assumes "blessed israel"
    "\<forall> x. blessed x \<longrightarrow> blessingMaintained x"
    "\<forall> x. blessingMaintained x \<longrightarrow> \<not> convertedToCurse x"
  shows "blessingMaintained israel \<and> \<not> convertedToCurse israel"
  using assms by auto

lemma a_new_volition_requires_a_change_in_the_good_for_the_agent_or_a_change_in_appraisal:
  fixes god :: "'kind"
    and changesWill goodChanges appraisalChanges :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. changesWill p \<longrightarrow> goodChanges p \<or> appraisalChanges p"
    "\<not> goodChanges god"
    "\<not> appraisalChanges god"
  shows "\<not> changesWill god"
  using unchanging_good_and_knowledge_exclude_change_of_will[where god=god and willChanges=changesWill and goodChanges=goodChanges and appraisalChanges=appraisalChanges, OF assms] .

lemma one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another:
  fixes earlier later :: "'kind"
    and firstPlan laterPlan :: "'kind \<Rightarrow> 'person"
  assumes "firstPlan = laterPlan"
    "firstPlan earlier \<noteq> firstPlan later"
  shows "(\<forall> t. firstPlan t = laterPlan t) \<and> laterPlan earlier \<noteq> laterPlan later"
  using assms by auto

lemma the_destruction_of_an_earlier_work_can_execute_a_single_plan_without_forming_a_new_intention:
  fixes earlier later :: "'kind"
    and firstPlan laterPlan :: "'kind \<Rightarrow> 'person"
    and present removed :: "'person"
  assumes "firstPlan = laterPlan"
    "firstPlan earlier = present"
    "firstPlan later = removed"
    "present \<noteq> removed"
  shows "laterPlan earlier \<noteq> laterPlan later \<and> firstPlan = laterPlan"
  proof -
  have e: "firstPlan earlier \<noteq> firstPlan later" using assms(2-4) by auto
  have r: "(\<forall> t. firstPlan t = laterPlan t) \<and> laterPlan earlier \<noteq> laterPlan later" using one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another[where earlier=earlier and later=later and firstPlan=firstPlan and laterPlan=laterPlan, OF assms(1) e] .
  show ?thesis using r assms(1) by blast
qed

lemma a_forecast_from_lesser_causes_and_a_prediction_from_the_first_cause_can_have_different_contents:
  fixes returnToLife :: "'kind"
    and lowerPowers divineAction realized :: "'kind \<Rightarrow> bool"
  assumes "\<not> lowerPowers returnToLife"
    "divineAction returnToLife"
    "\<forall> x. divineAction x \<longrightarrow> realized x"
  shows "realized returnToLife \<and> \<not> (\<forall> x. realized x \<longrightarrow> lowerPowers x)"
  using assms by auto

lemma the_fifteen_year_extension_in_hezekiahs_case_can_change_a_pronounced_term_without_extending_the_eternal_foreknowledge:
  fixes announced foreknown finalTerm :: "nat"
  assumes "finalTerm = announced + 15"
    "foreknown = finalTerm"
  shows "announced < foreknown \<and> finalTerm = foreknown \<and> finalTerm - announced = 15"
  using assms by presburger

lemma the_difference_between_two_dated_precepts_can_be_entailed_by_one_invariant_rule:
  fixes before after :: "'kind"
    and firstPlan nextPlan :: "'kind \<Rightarrow> 'person"
  assumes "firstPlan = nextPlan"
    "firstPlan before \<noteq> firstPlan after"
  shows "(\<forall> t. firstPlan t = nextPlan t) \<and> nextPlan before \<noteq> nextPlan after"
  using one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another[where earlier=before and later=after and firstPlan=firstPlan and laterPlan=nextPlan, OF assms] .

lemma immutability_gives_constancy_within_the_actual_choice_without_excluding_other_possible_orders:
  fixes actual alternative :: "'person"
    and now :: "'kind"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wills actual now"
    "\<forall> w t v. wills w t \<longrightarrow> wills w v"
    "\<not> wills alternative now"
  shows "(\<forall> t. wills actual t) \<and> \<not> (\<forall> w. wills w now)"
  using given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it[where actual=actual and alternative=alternative and now=now and wills=wills, OF assms] .

end
