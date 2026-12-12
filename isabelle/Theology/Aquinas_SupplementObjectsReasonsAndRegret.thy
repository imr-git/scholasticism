theory Aquinas_SupplementObjectsReasonsAndRegret
  imports Aquinas_SupplementKindsAndUnknownCircumstances Moral_Goodness Moral_Delight_Value Faith_Blasphemy
begin

lemma desiring_life_and_knowledge_as_goods_does_not_yet_settle_the_goodness_of_the_deliberate_will:
  fixes life :: "'kind"
    and naturallyDesired objectivelyGood orderedAct :: "'kind \<Rightarrow> bool"
  assumes "naturallyDesired life \<and> objectivelyGood life"
    "\<forall> k. naturallyDesired k \<longrightarrow> objectivelyGood k \<longrightarrow> orderedAct k"
  shows "orderedAct life"
  using assms by auto

lemma willing_under_an_appearance_of_good_would_guarantee_rectitude_only_if_the_appearance_were_sufficient:
  fixes willed appearsGood morallyRight :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. willed k \<longrightarrow> appearsGood k"
    "\<forall> k. appearsGood k \<longrightarrow> morallyRight k"
  shows "\<forall> k. willed k \<longrightarrow> morallyRight k"
  using assms by auto

lemma having_acquired_civic_virtue_in_life_yields_a_later_act_only_if_the_habit_both_remains_and_can_be_exercised:
  fixes habit :: "'kind"
    and acquired persists active praiseworthy :: "'kind \<Rightarrow> bool"
  assumes "acquired habit"
    "\<forall> h. acquired h \<longrightarrow> persists h"
    "\<forall> h. persists h \<longrightarrow> active h"
    "\<forall> h. active h \<longrightarrow> praiseworthy h"
  shows "praiseworthy habit"
  using assms by auto

lemma obstinacy_excludes_right_deliberate_choice_given_its_definition_as_fixation_away_from_the_end:
  fixes fixed turned right :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. fixed k \<longrightarrow> \<not> turned k"
    "\<forall> k. right k \<longrightarrow> turned k"
  shows "\<forall> k. fixed k \<longrightarrow> \<not> right k"
  using assms by auto

lemma the_symmetry_of_the_two_final_states_yields_exclusion_only_if_the_analogy_preserves_the_absence_of_an_opposite_act:
  fixes blessedContrary condemnedContrary :: "bool"
  assumes "\<not> blessedContrary"
    "condemnedContrary \<longrightarrow> blessedContrary"
  shows "\<not> condemnedContrary"
  using assms by auto

lemma natural_goodness_of_inclination_and_failure_of_deliberate_order_to_the_end_can_coexist:
  fixes choice :: "'kind"
    and naturallyInclined particularGood orderedToEnd goodWill :: "'kind \<Rightarrow> bool"
  assumes "naturallyInclined choice"
    "particularGood choice"
    "\<not> orderedToEnd choice"
    "\<forall> k. goodWill k \<longrightarrow> orderedToEnd k"
  shows "naturallyInclined choice \<and> particularGood choice \<and> \<not> goodWill choice"
  using willing_a_particular_good_does_not_ensure_an_ordered_deliberate_will[where choice=choice and aimsAtSomeGood=particularGood and orderedToFinalEnd=orderedToEnd and morallyGood=goodWill, OF assms(2-4)] assms(1) by blast

lemma a_naturally_fitting_object_can_be_chosen_under_a_defective_circumstance:
  fixes choice :: "'person"
    and circumstance :: "'kind"
    and fitting goodWill :: "'person \<Rightarrow> bool"
    and required observed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fitting choice"
    "required choice circumstance"
    "\<not> observed choice circumstance"
    "\<forall> p k. goodWill p \<longrightarrow> required p k \<longrightarrow> observed p k"
  shows "fitting choice \<and> \<not> goodWill choice"
  using circumstance_can_spoil_an_objectively_fitting_act[where fittingObject=fitting and entirelyGood=goodWill and required=required and observed=observed and a=choice and missing=circumstance, OF assms] .

lemma an_object_erroneously_apprehended_as_good_can_leave_the_deliberate_response_disordered:
  fixes choice :: "'person"
    and object :: "'kind"
    and restsIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and apparent fitting :: "'kind \<Rightarrow> bool"
    and ordered :: "'person \<Rightarrow> bool"
  assumes "apparent object"
    "\<not> fitting object"
    "restsIn choice object"
    "\<forall> p k. ordered p \<longrightarrow> restsIn p k \<longrightarrow> fitting k"
  shows "apparent object \<and> \<not> ordered choice"
  using apparent_good_does_not_ensure_unqualified_goodness[where restsIn=restsIn and seemsFitting=apparent and fitting=fitting and whollyGood=ordered and a=choice and g=object, OF assms] .

lemma both_the_loss_of_a_civic_habit_and_the_blocking_of_its_exercise_exclude_the_proposed_active_volition:
  fixes remains blocked exercises :: "bool"
  assumes "remains \<or> \<not> remains"
    "remains \<longrightarrow> blocked"
    "\<not> remains \<longrightarrow> \<not> exercises"
    "blocked \<longrightarrow> \<not> exercises"
  shows "\<not> exercises"
  using assms by auto

lemma continued_approval_rules_out_repudiation_of_the_deed_under_its_original_description:
  fixes person :: "'person"
    and approves repudiates :: "'person \<Rightarrow> bool"
  assumes "approves person"
    "\<forall> p. approves p \<longrightarrow> \<not> repudiates p"
  shows "\<not> repudiates person"
  using assms by auto

lemma wishing_an_act_undone_is_excluded_only_under_the_good_will_predicate_imputed_to_every_such_wish:
  fixes wishUndone goodWill :: "bool"
  assumes "wishUndone \<longrightarrow> goodWill"
    "\<not> goodWill"
  shows "\<not> wishUndone"
  using assms by auto

lemma the_irreversibility_analogy_excludes_a_regret_only_if_that_regret_reverses_the_original_choice:
  fixes regrets reverses :: "bool"
  assumes "\<not> reverses"
    "regrets \<longrightarrow> reverses"
  shows "\<not> regrets"
  using assms by auto

lemma extending_lack_of_repudiation_with_increasing_obstinacy_does_not_yet_exclude_sorrow_over_a_consequence:
  fixes earlier later :: "nat"
    and repudiates :: "nat \<Rightarrow> bool"
  assumes "earlier \<le> later"
    "\<not> repudiates earlier"
    "\<forall> x y. x \<le> y \<longrightarrow> \<not> repudiates x \<longrightarrow> \<not> repudiates y"
  shows "\<not> repudiates later"
  using assms by auto

lemma wisdoms_inward_repentance_can_be_true_on_a_consequential_reading_of_its_term:
  fixes person :: "'person"
    and grieving namedRepentance :: "'person \<Rightarrow> bool"
  assumes "grieving person"
    "\<forall> p. grieving p \<longrightarrow> namedRepentance p"
  shows "namedRepentance person"
  using assms by auto

lemma successive_delight_and_grief_allow_the_change_of_affect_reported_in_the_ethics:
  fixes before after :: "'kind"
    and delights grieves :: "'kind \<Rightarrow> bool"
  assumes "delights before \<and> \<not> grieves before"
    "grieves after"
  shows "before \<noteq> after \<and> (\<exists> t. grieves t)"
  using assms by auto

lemma sorrow_about_a_penalty_can_coexist_with_continued_approval_of_the_fault_itself:
  fixes person :: "'person"
    and regrets approves rejectsAct :: "'person \<Rightarrow> bool"
  assumes "regrets person"
    "approves person"
    "\<forall> p. approves p \<longrightarrow> \<not> rejectsAct p"
  shows "(regrets person \<and> \<not> rejectsAct person) \<and> \<not> (\<forall> p. regrets p \<longrightarrow> rejectsAct p)"
  using regret_for_a_penalty_does_not_entail_hatred_of_the_deed[where regretsPenalty=regrets and stillLovesDeed=approves and rejectsDeed=rejectsAct and a=person, OF assms] assms by blast

lemma still_willing_the_wrong_and_refusing_its_penalty_are_two_distinct_attitudes:
  fixes deed penalty :: "'kind"
    and willed :: "'kind \<Rightarrow> bool"
  assumes "willed deed \<and> \<not> willed penalty"
  shows "deed \<noteq> penalty"
  using assms by auto

lemma only_the_wish_grounded_in_the_faults_injustice_falls_under_this_good_will_rule:
  fixes consequenceWish rejectsInjustice goodRepentance :: "bool"
  assumes "consequenceWish \<and> \<not> rejectsInjustice"
    "goodRepentance \<longrightarrow> rejectsInjustice"
  shows "consequenceWish \<and> \<not> goodRepentance"
  using assms by auto

lemma regret_for_a_different_object_is_consistent_with_an_unchanged_evaluation_of_the_prior_choice:
  fixes deed penalty :: "'kind"
    and earlier later :: "'kind \<Rightarrow> bool"
  assumes "earlier deed \<and> later deed"
    "\<not> later penalty"
  shows "(earlier deed \<longleftrightarrow> later deed) \<and> deed \<noteq> penalty"
  using assms by auto

lemma continued_attraction_and_avoidance_because_of_a_penalty_can_coexist_in_the_worldly_example:
  fixes caseAtHand :: "'kind"
    and deterred repudiates :: "'kind \<Rightarrow> bool"
  assumes "deterred caseAtHand \<and> \<not> repudiates caseAtHand"
  shows "\<not> (\<forall> k. deterred k \<longrightarrow> repudiates k)"
  using assms by auto

end
