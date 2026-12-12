theory Aquinas_TheSheepsJudgmentDeliberationAndTheLimitsOfControl
  imports Aquinas_OneRationalAppetiteForTheVariedKindsOfGood Lombard_Consent_And_Free_Judgment_Arguments
begin

lemma pauls_unfinished_good_excludes_guaranteed_performance_of_every_good_he_wills:
  fixes bound just :: "'person"
    and willsGood completesGood redeemed performsGood :: "'person \<Rightarrow> bool"
  assumes "willsGood bound \<and> \<not> completesGood bound"
    "\<not> redeemed bound"
    "willsGood just \<and> \<not> completesGood just"
    "redeemed just"
    "performsGood just"
  shows "\<not> (\<forall> p. willsGood p \<longrightarrow> completesGood p) \<and> \<not> (\<forall> p. \<not> completesGood p \<longrightarrow> \<not> performsGood p) \<and> bound \<noteq> just"
  proof -
  note p = the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person[where unredeemed=bound and just=just and willsGood=willsGood and completesGood=completesGood and redeemed=redeemed and performsGood=performsGood, OF assms]
  show ?thesis using p assms by blast
qed

lemma denying_sufficiency_to_the_one_who_runs_does_not_remove_the_runners_own_activity:
  fixes journey :: "'episode"
    and performedMercifully performedByRunner succeeds sufficientAlone :: "'episode \<Rightarrow> bool"
  assumes "succeeds journey \<and> performedByRunner journey"
    "\<forall> e. succeeds e \<longrightarrow> performedMercifully e"
    "\<forall> e. performedMercifully e \<longrightarrow> \<not> sufficientAlone e"
  shows "(performedMercifully journey \<and> performedByRunner journey \<and> \<not> sufficientAlone journey) \<and> \<not> (\<forall> e. \<not> sufficientAlone e \<longrightarrow> \<not> performedByRunner e)"
  using assms by blast

lemma being_an_end_for_oneself_does_not_by_itself_make_one_the_first_efficient_cause_of_ones_willing:
  fixes person god :: "'agent"
    and forSakeOf earlierMover :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "forSakeOf person person"
    "earlierMover god person"
    "\<forall> x y. earlierMover x y \<longrightarrow> x \<noteq> y"
  shows "(forSakeOf person person \<and> god \<noteq> person) \<and> \<not> (\<forall> a. forSakeOf a a \<longrightarrow> \<not> (\<exists> c. earlierMover c a))"
  using assms by blast

lemma lack_of_control_over_a_step_falsifies_the_demand_for_unqualified_mastery_of_execution:
  fixes intended :: "'step"
    and chooses impeded canExecute :: "'step \<Rightarrow> bool"
  assumes "chooses intended"
    "impeded intended"
    "\<forall> s. impeded s \<longrightarrow> \<not> canExecute s"
  shows "(chooses intended \<and> \<not> canExecute intended) \<and> \<not> (\<forall> s. chooses s \<longrightarrow> canExecute s)"
  using assms by blast

lemma a_difference_in_apparent_ends_can_be_traced_to_prior_choices_if_the_resulting_characters_differ:
  fixes one two :: "'history"
    and character :: "'history \<Rightarrow> 'character"
    and appearance :: "'character \<Rightarrow> 'end"
    and pursued :: "'history \<Rightarrow> 'end"
  assumes "\<forall> h. pursued h = appearance (character h)"
    "appearance (character one) \<noteq> appearance (character two)"
  shows "pursued one \<noteq> pursued two \<and> character one \<noteq> character two \<and> one \<noteq> two"
  using assms by metis

lemma sirachs_two_alternatives_give_content_to_being_left_in_the_hand_of_ones_own_counsel:
  fixes fire water :: "'object"
    and canReach :: "'object \<Rightarrow> bool"
  assumes "canReach fire \<and> canReach water"
    "fire \<noteq> water"
  shows "(\<exists> x y. canReach x \<and> canReach y \<and> x \<noteq> y) \<and> \<not> (\<exists> sole. \<forall> x. canReach x \<longrightarrow> x = sole)"
  using assms by blast

lemma the_use_of_exhortation_as_an_appeal_to_judgment_presupposes_that_its_acceptance_can_make_a_difference:
  fixes heed ignore :: "'history"
    and attends :: "'history \<Rightarrow> bool"
    and response :: "'history \<Rightarrow> 'act"
  assumes "attends heed"
    "\<not> attends ignore"
    "response heed \<noteq> response ignore"
  shows "heed \<noteq> ignore \<and> \<not> (\<forall> x y. attends x \<longrightarrow> \<not> attends y \<longrightarrow> response x = response y)"
  using assms by blast

lemma the_stone_the_sheep_and_the_deliberating_person_exhibit_three_distinct_relations_to_judgment:
  fixes stone sheep person :: "'agent"
    and judges senses desires discerns freeJudgment :: "'agent \<Rightarrow> bool"
  assumes "\<not> judges stone"
    "judges sheep \<and> senses sheep \<and> desires sheep \<and> \<not> discerns sheep"
    "judges person \<and> freeJudgment person"
    "\<forall> a. freeJudgment a \<longrightarrow> discerns a"
  shows "(judges sheep \<and> \<not> freeJudgment sheep) \<and> stone \<noteq> sheep \<and> sheep \<noteq> person \<and> stone \<noteq> person"
  proof -
  have n: "\<not> freeJudgment sheep" using sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines[where animal=sheep and senses=senses and desires=desires and discerns=discerns and freeJudgment=freeJudgment] assms by blast
  show ?thesis using n assms by blast
qed

lemma opposed_practical_judgments_under_admissible_considerations_exclude_determination_to_one_response:
  fixes pursue avoid :: "'choice"
    and admissible fixed :: "'choice \<Rightarrow> bool"
  assumes "pursue \<noteq> avoid"
    "admissible pursue \<and> admissible avoid"
    "\<forall> x. fixed x \<longrightarrow> (\<forall> y. admissible y \<longrightarrow> y = x)"
  shows "(\<exists> x y. admissible x \<and> admissible y \<and> x \<noteq> y) \<and> \<not> (\<exists> x. fixed x)"
  proof -
  note n = rational_judgment_admits_opposed_particular_options[where pursue=pursue and avoid=avoid and judgedPossible=admissible and fixedTo=fixed, OF assms]
  show ?thesis using n assms by blast
qed

lemma a_desire_can_be_felt_against_the_judgment_of_reason_while_consented_execution_is_withheld:
  fixes temptation :: "'episode"
    and feels assents executes wantsNoUrge :: "'episode \<Rightarrow> bool"
  assumes "wantsNoUrge temptation"
    "feels temptation"
    "\<not> assents temptation"
    "\<forall> e. executes e \<longrightarrow> assents e"
  shows "(wantsNoUrge temptation \<and> feels temptation \<and> \<not> executes temptation) \<and> \<not> (\<forall> e. feels e \<longrightarrow> assents e)"
  proof -
  note h = sensitive_urge_alone_does_not_command_human_action[where urge=temptation and felt=feels and enacted=executes and consented=assents, OF assms(2,3,4)]
  show ?thesis using h assms by blast
qed

lemma the_good_choice_made_with_aid_and_the_earlier_inclination_distinguish_cooperation_from_self_sufficiency:
  fixes before after :: "'occasion"
    and inclined helped choosesGood :: "'occasion \<Rightarrow> bool"
  assumes "inclined before"
    "\<not> helped before"
    "\<forall> x. choosesGood x \<longrightarrow> helped x"
    "helped after \<and> inclined after"
    "\<forall> x. helped x \<longrightarrow> inclined x \<longrightarrow> choosesGood x"
  shows "(inclined before \<and> \<not> choosesGood before) \<and> (choosesGood after \<and> helped after) \<and> \<not> (\<forall> x. inclined x \<longrightarrow> choosesGood x)"
  proof -
  note h = natural_inclination_toward_the_good_can_precede_the_aid_required_for_effectively_choosing_it[where first=before and later=after and inclinesToGood=inclined and aided=helped and effectivelyChoosesGood=choosesGood, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_proximate_self_mover_can_act_voluntarily_while_depending_on_a_distinct_prior_cause:
  fixes god human stone :: "'agent"
    and natural voluntary :: "'mode"
    and mode actsAs :: "'agent \<Rightarrow> 'mode"
    and firstMoves :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and movesSelf :: "'agent \<Rightarrow> bool"
  assumes "firstMoves god human \<and> firstMoves god stone"
    "mode human = voluntary \<and> mode stone = natural"
    "\<forall> a. firstMoves god a \<longrightarrow> actsAs a = mode a"
    "movesSelf human"
    "god \<noteq> human"
  shows "(actsAs human = voluntary \<and> actsAs stone = natural) \<and> movesSelf human \<and> \<not> (\<forall> a. movesSelf a \<longrightarrow> \<not> (\<exists> c. c \<noteq> a \<and> firstMoves c a))"
  using assms by metis

lemma an_impediment_to_executing_a_choice_does_not_cancel_the_assisted_choice_itself:
  fixes route :: "'course"
    and chooses helped blocked reaches attributable :: "'course \<Rightarrow> bool"
  assumes "chooses route \<and> helped route"
    "blocked route"
    "\<forall> x. blocked x \<longrightarrow> \<not> reaches x"
    "\<forall> x. chooses x \<longrightarrow> helped x \<longrightarrow> attributable x"
  shows "(attributable route \<and> \<not> reaches route) \<and> \<not> (\<forall> x. attributable x \<longrightarrow> reaches x)"
  using assms by blast

lemma a_common_desire_for_happiness_can_persist_when_a_bodily_inclination_is_reviewed_and_refused:
  fixes follows resists :: "'occasion"
    and wantsHappiness bodilyPull accepts :: "'occasion \<Rightarrow> bool"
  assumes "\<forall> x. wantsHappiness x"
    "bodilyPull follows \<and> bodilyPull resists"
    "accepts follows \<and> \<not> accepts resists"
  shows "(wantsHappiness follows \<and> wantsHappiness resists) \<and> follows \<noteq> resists \<and> \<not> (\<forall> x. bodilyPull x \<longrightarrow> accepts x)"
  using assms by blast

lemma the_acquisition_of_a_disposition_can_change_how_strongly_one_option_attracts_without_settling_the_choice:
  fixes trained untrained :: "'history"
    and undertakes :: "'history \<Rightarrow> bool"
    and attraction :: "'history \<Rightarrow> nat"
    and consents :: "'history \<Rightarrow> bool"
  assumes "undertakes trained \<and> \<not> undertakes untrained"
    "attraction untrained < attraction trained"
    "\<not> consents trained"
  shows "trained \<noteq> untrained \<and> (\<exists> h. undertakes h \<and> \<not> consents h) \<and> \<not> (\<forall> x y. attraction x < attraction y \<longrightarrow> consents y)"
  using assms by blast

end
