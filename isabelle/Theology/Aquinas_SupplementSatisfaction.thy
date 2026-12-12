theory Aquinas_SupplementSatisfaction
  imports Aquinas_SupplementConfession
begin

lemma keeping_a_confidence_signifies_the_covering_of_forgiven_fault:
  fixes act :: "'e"
    and sacramental manifestsCovering keepsHidden disclosesFault :: "'e \<Rightarrow> bool"
  assumes "sacramental act"
      "(\<forall> x. sacramental x \<longrightarrow> manifestsCovering x)"
      "(\<forall> x. manifestsCovering x \<longrightarrow> keepsHidden x)"
      "(\<forall> x. keepsHidden x \<longrightarrow> \<not> disclosesFault x)"
  shows "\<not> disclosesFault act"
  using assms by blast

lemma indirect_disclosure_can_identify_a_penitent_or_fault:
  fixes circumstance :: "'e"
    and revealsFault identifiesPenitent coveredIndirectly :: "'e \<Rightarrow> bool"
  assumes "identifiesPenitent circumstance"
      "(\<forall> x. identifiesPenitent x \<longrightarrow> coveredIndirectly x)"
      "\<not> revealsFault circumstance"
  shows "coveredIndirectly circumstance \<and> \<not> revealsFault circumstance"
  using assms by blast

lemma participating_in_the_hearing_can_impose_a_duty_without_priestly_office:
  fixes listener :: "'e"
    and heardInNecessity owesSilence priest strictlyHoldsSeal :: "'e \<Rightarrow> bool"
  assumes "heardInNecessity listener"
      "(\<forall> x. heardInNecessity x \<longrightarrow> owesSilence x)"
      "\<not> priest listener"
      "(\<forall> x. strictlyHoldsSeal x \<longrightarrow> priest x)"
  shows "owesSilence listener \<and> \<not> strictlyHoldsSeal listener"
  using assms by blast

lemma the_medieval_permission_case_retains_an_independent_reason_for_silence:
  fixes report :: "'e"
    and permittedUnderNewTitle scandalRisk reasonForSilence :: "'e \<Rightarrow> bool"
  assumes "permittedUnderNewTitle report"
      "scandalRisk report"
      "(\<forall> x. scandalRisk x \<longrightarrow> reasonForSilence x)"
  shows "permittedUnderNewTitle report \<and> reasonForSilence report"
  using assms by blast

lemma having_independent_evidence_does_not_erase_the_confessional_source:
  fixes observation confession :: "'e"
    and event :: "'f"
    and supports :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sealed :: "'e \<Rightarrow> bool"
  assumes "supports observation event"
      "supports confession event"
      "\<not> sealed observation"
      "sealed confession"
  shows "supports observation event \<and> supports confession event \<and> observation \<noteq> confession"
  using assms by metis

lemma proportionate_recompense_has_the_formal_character_of_a_virtuous_mean:
  fixes satisfaction :: "'e"
    and proportionate exhibitsMean virtuousInForm :: "'e \<Rightarrow> bool"
  assumes "proportionate satisfaction"
      "(\<forall> x. proportionate x \<longrightarrow> exhibitsMean x)"
      "(\<forall> x. exhibitsMean x \<longrightarrow> virtuousInForm x)"
  shows "virtuousInForm satisfaction"
  using assms by blast

lemma self_imposed_recompense_for_a_prior_offense_belongs_to_penitential_justice:
  fixes act :: "'e"
    and restoresEquality assumedByOffender responseToOffense justice penitential :: "'e \<Rightarrow> bool"
  assumes "restoresEquality act"
      "(\<forall> x. restoresEquality x \<longrightarrow> justice x)"
      "assumedByOffender act"
      "responseToOffense act"
      "(\<forall> x. justice x \<longrightarrow> assumedByOffender x \<longrightarrow> responseToOffense x \<longrightarrow> penitential x)"
  shows "justice act \<and> penitential act"
  using assms by blast

lemma removing_an_occasion_does_not_make_free_resistance_superfluous:
  fixes situation :: "'e"
    and occasionRemoved freeWillYields relapse :: "'e \<Rightarrow> bool"
  assumes "occasionRemoved situation"
      "freeWillYields situation"
      "(\<forall> s. freeWillYields s \<longrightarrow> relapse s)"
  shows "occasionRemoved situation \<and> relapse situation"
  using assms by blast

lemma proportional_satisfaction_need_not_equal_the_gift_in_absolute_quantity:
  fixes response :: "'e"
    and returnsWhatOneCan acceptedInProportion exactEquivalence :: "'e \<Rightarrow> bool"
  assumes "returnsWhatOneCan response"
      "(\<forall> x. returnsWhatOneCan x \<longrightarrow> acceptedInProportion x)"
      "\<not> exactEquivalence response"
  shows "acceptedInProportion response \<and> \<not> exactEquivalence response"
  using assms by blast

lemma paying_anothers_debt_does_not_transfer_the_medicinal_effect:
  fixes penitent helper :: "'e"
    and payment :: "'f"
    and pays :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and dischargesDebtOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and personallyUndergoes receivesExerciseBenefit :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "pays helper payment"
      "(\<forall> p. pays p payment \<longrightarrow> dischargesDebtOf payment penitent)"
      "\<not> personallyUndergoes penitent payment"
      "(\<forall> p a. receivesExerciseBenefit p a \<longrightarrow> personallyUndergoes p a)"
  shows "dischargesDebtOf payment penitent \<and> \<not> receivesExerciseBenefit penitent payment"
  using assms by blast

lemma deliberate_retention_of_a_grave_fault_blocks_reconciliation:
  fixes penitent :: "'e"
    and retaining reconciled satisfies :: "'e \<Rightarrow> bool"
  assumes "retaining penitent"
      "(\<forall> x. retaining x \<longrightarrow> \<not> reconciled x)"
      "(\<forall> x. satisfies x \<longrightarrow> reconciled x)"
  shows "\<not> satisfies penitent"
  using assms by blast

lemma satisfactory_work_requires_the_charity_that_makes_it_acceptable:
  fixes work :: "'e"
    and satisfactory accepted formedByCharity :: "'e \<Rightarrow> bool"
  assumes "(\<forall> w. satisfactory w \<longrightarrow> accepted w)"
      "(\<forall> w. accepted w \<longrightarrow> formedByCharity w)"
      "\<not> formedByCharity work"
  shows "\<not> satisfactory work"
  using assms by blast

lemma later_charity_does_not_change_the_origin_of_a_completed_work:
  fixes work :: "'e"
    and acceptableWhenDone laterSatisfactory laterCharity :: "'e \<Rightarrow> bool"
  assumes "\<not> acceptableWhenDone work"
      "laterCharity work"
      "(\<forall> w. laterSatisfactory w \<longrightarrow> acceptableWhenDone w)"
  shows "laterCharity work \<and> \<not> laterSatisfactory work"
  using assms by blast

lemma a_habit_of_good_acts_can_grow_without_strict_merit:
  fixes act :: "'e"
    and habituates meritorious :: "'e \<Rightarrow> bool"
    and formedByCharity :: "'e \<Rightarrow> bool"
  assumes "habituates act"
      "\<not> formedByCharity act"
      "(\<forall> x. meritorious x \<longrightarrow> formedByCharity x)"
  shows "habituates act \<and> \<not> meritorious act"
  using assms by blast

lemma avoiding_new_debt_is_distinct_from_remitting_debt_already_incurred:
  fixes act :: "'e"
    and avertsOmission lessensExistingDebt removesFault :: "'e \<Rightarrow> bool"
  assumes "avertsOmission act"
      "\<not> removesFault act"
      "(\<forall> x. lessensExistingDebt x \<longrightarrow> removesFault x)"
  shows "avertsOmission act \<and> \<not> lessensExistingDebt act"
  using assms by blast

lemma satisfactory_work_must_both_honor_god_and_cost_the_offender:
  fixes act :: "'e"
    and satisfactory honors givesSomethingUp good penal :: "'e \<Rightarrow> bool"
  assumes "satisfactory act"
      "(\<forall> x. satisfactory x \<longrightarrow> honors x \<and> givesSomethingUp x)"
      "(\<forall> x. honors x \<longrightarrow> good x)"
      "(\<forall> x. givesSomethingUp x \<longrightarrow> penal x)"
  shows "good act \<and> penal act"
  using assms by blast

lemma a_patiently_accepted_affliction_can_become_the_sufferers_own_act:
  fixes trial :: "'e"
    and acceptedForPurification voluntaryRecompense satisfactory :: "'e \<Rightarrow> bool"
  assumes "acceptedForPurification trial"
      "(\<forall> e. acceptedForPurification e \<longrightarrow> voluntaryRecompense e)"
      "(\<forall> e. voluntaryRecompense e \<longrightarrow> satisfactory e)"
  shows "satisfactory trial"
  using assms by blast

lemma three_forms_of_satisfaction_correspond_to_three_kinds_of_goods:
  fixes alms fast prayer :: "'e"
    and external bodily spiritual :: "'f"
    and addresses :: "'e \<Rightarrow> 'f"
    and covers :: "'f \<Rightarrow> bool"
  assumes "addresses alms = external \<and> addresses fast = bodily \<and> addresses prayer = spiritual"
      "(\<forall> x. covers (addresses x))"
  shows "covers external \<and> covers bodily \<and> covers spiritual"
  using assms by metis

lemma an_innocent_subject_can_have_penitential_habit_without_an_act_of_penance:
  fixes innocent :: "'e"
    and hasGrace infusedHabit committedSin repents :: "'e \<Rightarrow> bool"
  assumes "hasGrace innocent"
      "(\<forall> x. hasGrace x \<longrightarrow> infusedHabit x)"
      "\<not> committedSin innocent"
      "(\<forall> x. repents x \<longrightarrow> committedSin x)"
  shows "infusedHabit innocent \<and> \<not> repents innocent"
  using assms by blast

lemma a_remaining_habit_can_have_a_new_act_at_the_end:
  fixes blessed :: "'e"
    and oncePenitent retainsHabit givesThanks presentlySorrowful :: "'e \<Rightarrow> bool"
  assumes "oncePenitent blessed"
      "(\<forall> x. oncePenitent x \<longrightarrow> retainsHabit x)"
      "(\<forall> x. retainsHabit x \<longrightarrow> givesThanks x)"
      "\<not> presentlySorrowful blessed"
  shows "retainsHabit blessed \<and> givesThanks blessed \<and> \<not> presentlySorrowful blessed"
  using assms by blast

lemma irremissible_fault_provides_no_object_for_penitential_virtue:
  fixes fallen :: "'e"
    and remissibleFault canExercise bearsHabit :: "'e \<Rightarrow> bool"
  assumes "\<not> remissibleFault fallen"
      "(\<forall> x. canExercise x \<longrightarrow> remissibleFault x)"
      "(\<forall> x. bearsHabit x \<longrightarrow> canExercise x)"
  shows "\<not> bearsHabit fallen"
  using assms by blast

end
