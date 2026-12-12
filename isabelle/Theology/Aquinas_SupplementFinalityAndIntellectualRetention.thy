theory Aquinas_SupplementFinalityAndIntellectualRetention
  imports Aquinas_SupplementDescriptionOfAnObjectAndComparativePreference Objects_Of_Injurious_Speech_Disputed Aquinas_ReflectiveKnowledge Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma the_continuation_of_ill_will_requires_a_rule_invariant_across_states_to_generate_new_demerit:
  fixes act :: "'kind"
    and illWill newlyEarned :: "'kind \<Rightarrow> bool"
  assumes "illWill act"
    "\<forall> k. illWill k \<longrightarrow> newlyEarned k"
  shows "newlyEarned act"
  using assms by auto

lemma transferring_the_serpents_case_to_a_human_requires_an_analogy_covering_the_later_operation:
  fixes serpent human :: "'kind"
    and leads incurs :: "'kind \<Rightarrow> bool"
  assumes "leads serpent"
    "leads serpent \<longrightarrow> leads human"
    "\<forall> k. leads k \<longrightarrow> incurs k"
  shows "incurs human"
  using assms by auto

lemma self_caused_necessity_can_keep_an_act_imputable_without_yet_establishing_a_new_postmortem_award:
  fixes priorVoluntary laterNecessary attributable :: "bool"
  assumes "priorVoluntary \<and> laterNecessary"
    "priorVoluntary \<longrightarrow> laterNecessary \<longrightarrow> attributable"
  shows "attributable"
  using assms by auto

lemma classifying_obstinacy_as_an_existing_penalty_excludes_new_demerit_if_the_two_roles_cannot_coincide:
  fixes act :: "'kind"
    and penalty freshGround :: "'kind \<Rightarrow> bool"
  assumes "penalty act"
    "\<forall> k. penalty k \<longrightarrow> \<not> freshGround k"
  shows "\<not> freshGround act"
  using assms by auto

lemma the_absence_of_any_further_award_at_the_final_term_excludes_new_merit_or_demerit:
  fixes last :: "'kind"
    and subsequent merit demerit :: "'kind \<Rightarrow> bool"
  assumes "\<not> subsequent last"
    "\<forall> k. merit k \<longrightarrow> subsequent k"
    "\<forall> k. demerit k \<longrightarrow> subsequent k"
  shows "\<not> merit last \<and> \<not> demerit last"
  using merit_or_demerit_requires_a_further_award_still_to_be_received[where finalState=last and furtherAward=subsequent and meritsAnew=merit and incursNewDemerit=demerit, OF assms] .

lemma final_closure_of_both_awards_differs_from_intermediate_closure_of_the_principal_award_only:
  fixes intermediatePrincipal finalPrincipal intermediateSecondary finalSecondary :: "nat"
  assumes "intermediatePrincipal = finalPrincipal"
    "intermediateSecondary < finalSecondary"
  shows "intermediatePrincipal = finalPrincipal \<and> intermediateSecondary \<noteq> finalSecondary"
  using assms by auto

lemma the_later_summa_can_allow_an_increase_of_secondary_joy_without_a_new_act_of_meriting:
  fixes event :: "'kind"
    and expresses inWay newDemerit secondaryIncrease :: "'kind \<Rightarrow> bool"
  assumes "expresses event"
    "\<not> inWay event"
    "\<forall> k. newDemerit k \<longrightarrow> inWay k"
    "secondaryIncrease event"
  shows "(\<exists> k. expresses k \<and> \<not> newDemerit k) \<and> \<not> (\<forall> k. secondaryIncrease k \<longrightarrow> newDemerit k)"
  proof -
    have earlier: "\<exists>k. expresses k \<and> \<not> newDemerit k" using wrongful_expression_and_newly_acquired_demerit_are_distinct_when_the_state_of_meriting_has_ended[where expressesIllWill=expresses and inStateOfMerit=inWay and newDemerit=newDemerit and act=event, OF assms(1-3)] .
    have excluded: "\<not> newDemerit event" using assms(2,3) by blast
    show ?thesis using earlier excluded assms(4) by blast
  qed

lemma lombards_two_names_for_the_persistent_will_leave_the_temporal_condition_on_earning_unchanged:
  fixes lost :: "'person"
    and one two :: "'kind"
    and calledSin :: "'kind \<Rightarrow> bool"
    and regrets corrects penalty wayfarer earns :: "'person \<Rightarrow> bool"
  assumes "\<not> calledSin one"
    "calledSin two"
    "regrets lost"
    "\<not> corrects lost"
    "penalty lost"
    "\<not> wayfarer lost"
    "\<forall> p. earns p \<longrightarrow> wayfarer p"
  shows "one \<noteq> two \<and> (regrets lost \<and> \<not> corrects lost) \<and> (penalty lost \<and> \<not> earns lost)"
  using the_two_readings_of_the_persistent_will_agree_on_penalty_and_exclude_a_new_merit_of_punishment[where lost=lost and first=one and second=two and countsAsSin=calledSin and repents=regrets and corrects=corrects and willIsPenalty=penalty and wayfarer=wayfarer and earns=earns, OF assms] .

lemma attaining_the_worst_admitted_state_can_end_further_decline_without_counting_as_an_advantage:
  fixes earlier last :: "nat"
    and admissible :: "nat \<Rightarrow> bool"
  assumes "earlier < last"
    "\<forall> x. admissible x \<longrightarrow> x \<le> last"
  shows "earlier < last \<and> \<not> (\<exists> x. admissible x \<and> last < x)"
  using assms by (meson not_less)

lemma a_secondary_effect_grounded_in_an_angelic_ministry_cannot_be_transferred_to_every_departed_human:
  fixes human demon :: "'kind"
    and ministry secondaryOnThisGround :: "'kind \<Rightarrow> bool"
  assumes "ministry demon \<and> \<not> ministry human"
    "\<forall> k. secondaryOnThisGround k \<longrightarrow> ministry k"
  shows "ministry demon \<and> \<not> secondaryOnThisGround human"
  using assms by auto

lemma attribution_to_an_earlier_voluntary_cause_and_absence_of_new_acquisition_are_compatible:
  fixes prior later :: "'kind"
    and attributable newDemerit :: "'kind \<Rightarrow> bool"
  assumes "attributable prior"
    "\<not> newDemerit later"
  shows "attributable prior \<and> \<not> newDemerit later"
  using assms by auto

lemma the_absence_of_delight_excludes_actual_reflection_only_if_reflecting_always_causes_delight:
  fixes considers delights :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. considers k \<longrightarrow> delights k"
    "\<forall> k. \<not> delights k"
  shows "\<forall> k. \<not> considers k"
  using assms by auto

lemma the_distraction_argument_requires_the_same_dependence_of_attention_on_bodily_pain_in_both_states:
  fixes pain distracted considers :: "bool"
  assumes "pain"
    "pain \<longrightarrow> distracted"
    "distracted \<longrightarrow> \<not> considers"
  shows "\<not> considers"
  using assms by auto

lemma elapsed_time_can_force_forgetting_only_if_the_relevant_change_occurs_during_it:
  fixes duration change forgets :: "bool"
  assumes "duration"
    "duration \<longrightarrow> change"
    "change \<longrightarrow> forgets"
  shows "forgets"
  using assms by auto

lemma lukes_command_to_remember_supposes_access_to_at_least_one_former_good:
  fixes oldGood :: "'kind"
    and recalled fromLife :: "'kind \<Rightarrow> bool"
  assumes "recalled oldGood \<and> fromLife oldGood"
  shows "\<exists> k. recalled k \<and> fromLife k"
  using assms by auto

lemma retained_intellectual_knowledge_and_possible_exercise_have_distinct_premises:
  fixes habit :: "'kind"
    and mental losesSubject destroyed lost usable :: "'kind \<Rightarrow> bool"
  assumes "mental habit"
    "\<forall> k. mental k \<longrightarrow> \<not> losesSubject k"
    "\<forall> k. lost k \<longrightarrow> losesSubject k \<or> destroyed k"
    "\<not> destroyed habit"
    "\<forall> k. \<not> lost k \<longrightarrow> usable k"
  shows "\<not> lost habit \<and> usable habit"
  proof -
    have stays: "\<not> lost habit" using the_intellectual_component_of_science_survives_separation[where habit=habit and inIntellect=mental and losesSubject=losesSubject and destroyedByContrary=destroyed and lost=lost, OF assms(1-4)] .
    show ?thesis using stays assms(5) by blast
  qed

lemma retained_knowledge_may_cause_grief_through_its_object_or_through_recognition_of_its_imperfection:
  fixes lostGood ignorance :: "'kind"
    and considered painfulObject perceivedDefect grieves :: "'kind \<Rightarrow> bool"
  assumes "considered lostGood \<and> painfulObject lostGood"
    "considered ignorance \<and> perceivedDefect ignorance"
    "\<forall> k. painfulObject k \<longrightarrow> grieves k"
    "\<forall> k. perceivedDefect k \<longrightarrow> grieves k"
  shows "(considered lostGood \<and> grieves lostGood) \<and> (considered ignorance \<and> grieves ignorance)"
  using assms by auto

lemma pleasantness_considered_in_itself_is_compatible_with_grief_from_a_circumstance:
  fixes memory :: "'kind"
    and considered pleasurable :: "'kind \<Rightarrow> bool"
  assumes "considered memory \<and> \<not> pleasurable memory"
  shows "\<not> (\<forall> k. considered k \<longrightarrow> pleasurable k)"
  using assms by auto

lemma a_different_relation_to_the_body_can_leave_contemplation_uninterrupted_despite_suffering:
  fixes thought :: "'kind"
    and distressed considers :: "'kind \<Rightarrow> bool"
  assumes "distressed thought \<and> considers thought"
  shows "\<not> (\<forall> k. distressed k \<longrightarrow> \<not> considers k)"
  using assms by auto

lemma without_the_relevant_change_duration_alone_fails_as_a_sufficient_cause_of_forgetting:
  fixes after change forgetFromTime :: "bool"
  assumes "after \<longrightarrow> \<not> change"
    "\<not> after \<longrightarrow> \<not> change"
    "after \<or> \<not> after"
    "forgetFromTime \<longrightarrow> change"
  shows "\<not> forgetFromTime"
  using assms by auto

end
