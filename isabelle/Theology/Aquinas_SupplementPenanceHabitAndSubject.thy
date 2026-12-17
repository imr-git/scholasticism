theory Aquinas_SupplementPenanceHabitAndSubject
  imports Aquinas_SupplementReparationAndCost
begin

lemma the_absence_of_committed_evil_excludes_lament_for_ones_own_commission:
  fixes innocent :: "'e"
    and committed lamentsOwnCommission :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> deed. \<not> committed innocent deed)"
      "(\<forall> x y. lamentsOwnCommission x y \<longrightarrow> committed x y)"
  shows "\<not> ((\<exists> deed. lamentsOwnCommission innocent deed))"
  using assms by blast

lemma no_present_liability_excludes_penance_only_if_the_name_implies_present_punishment:
  fixes innocent :: "'e"
    and presentlyLiable hasPenance :: "'e \<Rightarrow> bool"
  assumes "\<not> presentlyLiable innocent"
      "(\<forall> x. hasPenance x \<longrightarrow> presentlyLiable x)"
  shows "\<not> hasPenance innocent"
  using assms by blast

lemma universal_innocence_excludes_the_present_execution_of_vindicatory_justice:
  fixes guilty subjectOfVindication :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. \<not> guilty x)"
      "(\<forall> x. subjectOfVindication x \<longrightarrow> guilty x)"
  shows "\<not> ((\<exists> x. subjectOfVindication x))"
  using assms by blast

lemma the_infusion_of_all_virtues_extends_to_penance_in_the_baptized_innocent:
  fixes child :: "'e"
    and penance :: "'f"
    and baptized :: "'e \<Rightarrow> bool"
    and virtue :: "'f \<Rightarrow> bool"
    and receivesHabit :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "baptized child"
      "virtue penance"
      "(\<forall> x v. baptized x \<longrightarrow> virtue v \<longrightarrow> receivesHabit x v)"
  shows "receivesHabit child penance"
  using assms by blast

lemma the_capacity_for_healing_does_not_presuppose_prior_illness_in_the_person_healable:
  fixes person :: "'e"
    and previouslyIll healable bearsHabit :: "'e \<Rightarrow> bool"
  assumes "\<not> previouslyIll person"
      "healable person"
      "(\<forall> x. healable x \<longrightarrow> bearsHabit x)"
  shows "\<not> previouslyIll person \<and> bearsHabit person"
  using assms by blast

lemma a_habit_that_mortal_sin_destroys_can_be_exercised_for_a_later_fault_only_while_it_remains:
  fixes laterFault :: "'e"
    and mortal venial retainsInitialHabit exerciseInitialHabit :: "'e \<Rightarrow> bool"
  assumes "mortal laterFault \<or> venial laterFault"
      "(\<forall> x. mortal x \<longrightarrow> \<not> retainsInitialHabit x)"
      "(\<forall> x. exerciseInitialHabit x \<longrightarrow> retainsInitialHabit x)"
  shows "exerciseInitialHabit laterFault \<longrightarrow> venial laterFault"
  using assms by blast

lemma present_exemption_and_possible_future_liability_are_distinguished_by_the_time_of_the_offense:
  fixes now laterTime :: "nat"
    and incursLiability :: "nat \<Rightarrow> bool"
  assumes "\<not> incursLiability now"
      "incursLiability laterTime"
  shows "now \<noteq> laterTime"
  using assms by metis

lemma a_community_without_actual_faults_can_retain_the_habit_appropriate_to_possible_faults:
  fixes community :: "'e"
    and possibleFault actualFault punitiveHabit exercisesJustice :: "'e \<Rightarrow> bool"
  assumes "possibleFault community"
      "\<not> actualFault community"
      "(\<forall> x. possibleFault x \<longrightarrow> punitiveHabit x)"
      "(\<forall> x. exercisesJustice x \<longrightarrow> actualFault x)"
  shows "punitiveHabit community \<and> \<not> exercisesJustice community"
  using assms an_innocent_subject_can_have_penitential_habit_without_an_act_of_penance by metis

lemma painless_recollection_rules_out_penance_under_the_present_definition_by_sorrow:
  fixes blessed :: "'e"
    and inPain presentlyPenitent :: "'e \<Rightarrow> bool"
  assumes "\<not> inPain blessed"
      "(\<forall> x. presentlyPenitent x \<longrightarrow> inPain x)"
  shows "\<not> presentlyPenitent blessed"
  using assms by blast

lemma conformity_to_christ_would_exclude_penance_only_if_it_were_uniform_across_different_histories:
  fixes christ blessed :: "'e"
    and hasPenitentialHabit :: "'e \<Rightarrow> bool"
    and conformsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conformsTo blessed christ"
      "\<not> hasPenitentialHabit christ"
      "(\<forall> x y. conformsTo x y \<longrightarrow> hasPenitentialHabit x \<longrightarrow> hasPenitentialHabit y)"
  shows "\<not> hasPenitentialHabit blessed"
  using assms by blast

lemma permanent_absence_of_every_exercise_would_make_the_habit_useless_under_the_objectors_principle:
  fixes habit :: "'e"
    and hasAnyAct servesAnEnd :: "'e \<Rightarrow> bool"
  assumes "\<not> hasAnyAct habit"
      "(\<forall> x. servesAnEnd x \<longrightarrow> hasAnyAct x)"
  shows "\<not> servesAnEnd habit"
  using assms by blast

lemma penance_as_a_part_of_justice_persists_on_the_rule_for_its_parts:
  fixes penance justice :: "'e"
    and partOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and remains :: "'e \<Rightarrow> bool"
  assumes "partOf penance justice"
      "remains justice"
      "(\<forall> x y. partOf x y \<longrightarrow> remains y \<longrightarrow> remains x)"
  shows "remains penance"
  using assms by blast

lemma the_regret_attributed_to_abraham_transfers_to_faults_only_on_the_a_fortiori_reading:
  fixes omittedOptional committedEvil :: "'e"
    and regret :: "'e \<Rightarrow> bool"
    and greaterReason :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "regret omittedOptional"
      "greaterReason committedEvil omittedOptional"
      "(\<forall> x y. greaterReason x y \<longrightarrow> regret y \<longrightarrow> regret x)"
  shows "regret committedEvil"
  using assms by blast

lemma impeccability_excludes_possible_penitential_matter_for_christ_in_a_way_not_shared_by_every_blessed_person:
  fixes christ other :: "'e"
    and couldHaveSinned :: "'e \<Rightarrow> bool"
  assumes "\<not> couldHaveSinned christ"
      "couldHaveSinned other"
  shows "\<not> ((\<forall> x. couldHaveSinned x \<longleftrightarrow> couldHaveSinned christ))"
  using assms by blast

lemma thanksgiving_gives_a_remaining_habit_an_act_without_restoring_earthly_sorrow:
  fixes habit :: "'e"
    and givesThanks earthlySorrow useless :: "'e \<Rightarrow> bool"
  assumes "givesThanks habit"
      "\<not> earthlySorrow habit"
      "(\<forall> x. givesThanks x \<longrightarrow> \<not> useless x)"
  shows "\<not> useless habit \<and> \<not> earthlySorrow habit"
  using assms by blast

lemma an_antecedent_wish_for_good_does_not_entail_consequent_dissent_from_divine_providence:
  fixes event :: "'e"
    and wouldWishOtherwiseAntecedently acceptsConsequently :: "'e \<Rightarrow> bool"
  assumes "wouldWishOtherwiseAntecedently event"
      "acceptsConsequently event"
  shows "\<not> ((\<forall> x. wouldWishOtherwiseAntecedently x \<longrightarrow> \<not> acceptsConsequently x))"
  using assms by blast

lemma demonic_fear_yields_penitential_virtue_only_if_the_beginning_guarantees_the_completed_virtue:
  fixes demon :: "'e"
    and fears hasVirtue :: "'e \<Rightarrow> bool"
  assumes "fears demon"
      "(\<forall> x. fears x \<longrightarrow> hasVirtue x)"
  shows "hasVirtue demon"
  using assms by blast

lemma regret_experienced_as_punishment_does_not_by_itself_specify_a_virtuous_act:
  fixes demon :: "'e"
    and bad experiencesRegret :: "'e \<Rightarrow> bool"
  assumes "bad demon"
      "(\<forall> x. bad x \<longrightarrow> experiencesRegret x)"
  shows "experiencesRegret demon"
  using assms by blast

lemma a_natural_direction_of_motion_proves_return_from_fault_only_if_it_governs_free_choice:
  fixes angel :: "'e"
    and departedFromGood naturallyDirectedToGood canReturnByChoice :: "'e \<Rightarrow> bool"
  assumes "departedFromGood angel"
      "naturallyDirectedToGood angel"
      "(\<forall> x. departedFromGood x \<longrightarrow> naturallyDirectedToGood x \<longrightarrow> canReturnByChoice x)"
  shows "canReturnByChoice angel"
  using assms by blast

lemma an_analogy_between_separated_souls_and_angels_yields_identical_penitential_habits_only_if_prior_histories_are_irrelevant:
  fixes soul angel :: "'e"
    and alikePresently :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hasHabit :: "'e \<Rightarrow> bool"
  assumes "alikePresently soul angel"
      "hasHabit soul"
      "(\<forall> x y. alikePresently x y \<longrightarrow> hasHabit x \<longrightarrow> hasHabit y)"
  shows "hasHabit angel"
  using assms by blast

lemma the_impossibility_of_restoring_a_fallen_angel_to_life_excludes_a_virtue_ordered_to_that_restoration:
  fixes fallen :: "'e"
    and canBeRestored canExercise bearsHabit :: "'e \<Rightarrow> bool"
  assumes "\<not> canBeRestored fallen"
      "(\<forall> x. canExercise x \<longrightarrow> canBeRestored x)"
      "(\<forall> x. bearsHabit x \<longrightarrow> canExercise x)"
  shows "\<not> bearsHabit fallen"
  using assms irremissible_fault_provides_no_object_for_penitential_virtue by metis

lemma incorporeality_excludes_penance_under_the_contrarys_bodily_condition:
  fixes angel :: "'e"
    and bodilyWeakness canRepent :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilyWeakness angel"
      "(\<forall> x. canRepent x \<longrightarrow> bodilyWeakness x)"
  shows "\<not> canRepent angel"
  using assms by blast

lemma a_movement_of_regret_and_a_penitential_virtue_can_be_separated_in_the_same_fallen_subject:
  fixes demon :: "'e"
    and fearful experiencesMovement bearsVirtue :: "'e \<Rightarrow> bool"
  assumes "fearful demon"
      "(\<forall> x. fearful x \<longrightarrow> experiencesMovement x)"
      "\<not> bearsVirtue demon"
  shows "experiencesMovement demon \<and> \<not> bearsVirtue demon"
  using assms by blast

lemma an_inclination_of_nature_can_coexist_with_a_will_fixed_against_amendment:
  fixes fallen :: "'e"
    and naturallyDirectedToGood freelyCanAmend exercisesVirtue :: "'e \<Rightarrow> bool"
  assumes "naturallyDirectedToGood fallen"
      "\<not> freelyCanAmend fallen"
      "(\<forall> x. exercisesVirtue x \<longrightarrow> freelyCanAmend x)"
  shows "naturallyDirectedToGood fallen \<and> \<not> exercisesVirtue fallen"
  using assms by blast

lemma present_similarity_does_not_erase_a_difference_concerning_remissible_past_fault:
  fixes soul angel :: "'e"
    and alikeNow :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hadPossibleRemissibleFault :: "'e \<Rightarrow> bool"
  assumes "alikeNow soul angel"
      "hadPossibleRemissibleFault soul"
      "\<not> hadPossibleRemissibleFault angel"
  shows "\<not> ((\<forall> x y. alikeNow x y \<longrightarrow> (hadPossibleRemissibleFault x \<longleftrightarrow> hadPossibleRemissibleFault y)))"
  using assms by blast

end
