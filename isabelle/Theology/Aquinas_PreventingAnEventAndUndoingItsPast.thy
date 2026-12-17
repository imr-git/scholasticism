theory Aquinas_PreventingAnEventAndUndoingItsPast
  imports Aquinas_ThePossibleObjectOfAnActivePower
begin

lemma restoring_sight_implies_undoing_a_past_run_only_under_the_proposed_ordering_of_impossibilities:
  fixes restoreSight undoRun :: "'kind"
    and difficulty :: "'kind \<Rightarrow> nat"
    and reachable :: "'kind \<Rightarrow> bool"
  assumes "reachable restoreSight"
    "difficulty undoRun \<le> difficulty restoreSight"
    "\<forall> x y. reachable y \<longrightarrow> difficulty x \<le> difficulty y \<longrightarrow> reachable x"
  shows "reachable undoRun"
  using assms by auto

lemma transferring_preventability_to_retrospective_erasure_requires_identifying_the_two_objects_of_power:
  fixes earlier later :: "'person"
    and prevent erase :: "'kind"
    and available :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> d. available earlier d \<longleftrightarrow> available later d"
    "available earlier prevent"
    "prevent = erase"
  shows "available later prevent \<and> available later erase"
  using assms by auto

lemma ranking_charity_above_virginity_entails_erasure_only_if_repairing_a_state_restores_its_entire_history:
  fixes charity virginity :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and restorable lossErasable :: "'kind \<Rightarrow> bool"
  assumes "rank virginity \<le> rank charity"
    "restorable charity"
    "\<forall> s t. rank s \<le> rank t \<longrightarrow> restorable t \<longrightarrow> restorable s"
    "\<forall> s. restorable s \<longrightarrow> lossErasable s"
  shows "restorable virginity \<and> lossErasable virginity"
  using assms by auto

lemma remission_of_a_penalty_and_the_absence_of_a_prior_fall_have_distinct_conditions_in_jeromes_exhortation:
  fixes fall :: "'kind"
    and occurred pardonable historyCanExclude :: "'kind \<Rightarrow> bool"
  assumes "occurred fall"
    "pardonable fall"
    "\<forall> e. historyCanExclude e \<longrightarrow> \<not> occurred e"
  shows "(pardonable fall \<and> \<not> historyCanExclude fall) \<and> (\<forall> e. occurred e \<longrightarrow> \<not> historyCanExclude e)"
  using assms by auto

lemma in_every_history_sharing_the_actual_past_a_past_occurrence_remains_true_and_its_negation_is_unrealizable:
  fixes actual :: "'person"
    and run :: "'kind"
    and occurred :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and samePast :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "occurred actual run"
    "\<forall> w v e. samePast w v \<longrightarrow> occurred w e \<longrightarrow> occurred v e"
  shows "(\<not> (\<exists> v. samePast actual v \<and> \<not> occurred v run)) \<and> (\<forall> v. (\<not> occurred v run) \<longrightarrow> \<not> samePast actual v)"
  using a_fixed_past_event_cannot_be_unhappened[where actualHistory=actual and event=run and occurred=occurred and samePast=samePast, OF assms] by blast

lemma successive_life_and_death_are_consistent_while_conflicting_descriptions_of_the_same_past_condition_are_not:
  fixes restored :: "'person"
    and before after :: "'kind"
    and living ran :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> living restored before \<and> living restored after"
  shows "(\<exists> p. \<not> living p before \<and> living p after) \<and> before \<noteq> after \<and> \<not> (\<exists> p t. ran p t \<and> \<not> ran p t)"
  using assms by metis

lemma a_fixed_power_can_cover_the_same_event_under_two_tenses_while_the_opportunity_to_prevent_it_expires:
  fixes futureWords pastWords event earlier later :: "'kind"
    and names power :: "'kind \<Rightarrow> 'kind"
    and occurs alreadyFixed canPrevent :: "'kind \<Rightarrow> bool"
  assumes "names futureWords = event"
    "names pastWords = event"
    "futureWords \<noteq> pastWords"
    "canPrevent earlier"
    "occurs later"
    "\<forall> t. occurs t \<longrightarrow> alreadyFixed t"
    "\<forall> t. alreadyFixed t \<longrightarrow> \<not> canPrevent t"
  shows "power (names futureWords) = power (names pastWords) \<and> (canPrevent earlier \<and> \<not> canPrevent later) \<and> earlier \<noteq> later"
  using the_same_resurrection_under_different_tenses_has_one_object_of_power[where futureWords=futureWords and pastWords=pastWords and resurrection=event and designates=names and power=power, OF assms(1-3)] assms(4-7) by metis

lemma a_restored_present_condition_does_not_imply_an_uninterrupted_history_of_possessing_it:
  fixes earlier later :: "'kind"
    and charity :: "'kind \<Rightarrow> bool"
  assumes "\<not> charity earlier"
    "charity later"
  shows "(charity later \<and> \<not> (\<forall> t. charity t)) \<and> earlier \<noteq> later"
  using assms by auto

end
