theory Aquinas_SupplementWholeAndEnd
  imports Aquinas_SupplementOrderOfRenewal
begin

lemma job_would_exclude_all_rising_only_if_the_condition_introduced_by_until_never_occurs:
  fixes rises heavenPasses :: "'e \<Rightarrow> bool"
  assumes "(\<forall> t. rises t \<longrightarrow> heavenPasses t)"
      "(\<forall> t. \<not> heavenPasses t)"
  shows "\<not> ((\<exists> t. rises t))"
  using assms by blast

lemma a_living_soul_and_a_body_not_alive_at_the_bush_do_not_entail_that_no_future_body_will_live:
  fixes thenTime later :: "'e"
    and soulLives bodyLives :: "'e \<Rightarrow> bool"
  assumes "soulLives thenTime \<and> \<not> bodyLives thenTime"
      "bodyLives later"
  shows "((\<exists> t. soulLives t \<and> \<not> bodyLives t)) \<and> \<not> ((\<forall> t. \<not> bodyLives t))"
  using assms by blast

lemma paying_only_the_operator_would_suffice_if_the_soul_were_the_whole_operator_and_the_body_only_its_instrument:
  fixes body :: "'e"
    and operator rewardOwed :: "'e \<Rightarrow> bool"
  assumes "\<not> operator body"
      "(\<forall> x. rewardOwed x \<longrightarrow> operator x)"
  shows "\<not> rewardOwed body"
  using assms by blast

lemma finality_would_follow_from_maximal_perfection_only_under_the_objections_estimate_of_separation:
  fixes separation :: "'e"
    and maximal finalState :: "'e \<Rightarrow> bool"
  assumes "maximal separation"
      "(\<forall> x. maximal x \<longrightarrow> finalState x)"
  shows "finalState separation"
  using assms by blast

lemma permanence_of_one_penalty_extends_to_another_only_if_both_share_the_unexpiated_ground_of_permanence:
  fixes spiritual bodily :: "'e"
    and unexpiated permanent :: "'e \<Rightarrow> bool"
  assumes "unexpiated spiritual"
      "unexpiated spiritual \<longrightarrow> unexpiated bodily"
      "(\<forall> d. unexpiated d \<longrightarrow> permanent d)"
  shows "permanent bodily"
  using assms by blast

lemma the_vulgates_skin_and_rising_in_job_require_a_bodily_referent_under_the_contrarys_interpretation:
  fixes speaker :: "'e"
    and clothedInSkin bodilyRising :: "'e \<Rightarrow> bool"
  assumes "clothedInSkin speaker"
      "(\<forall> x. clothedInSkin x \<longrightarrow> bodilyRising x)"
  shows "bodilyRising speaker"
  using assms by blast

lemma overcoming_the_effect_of_adams_sin_extends_to_death_when_death_is_included_among_those_effects:
  fixes death :: "'e"
    and effectOfAdam repairedInChrist :: "'e \<Rightarrow> bool"
  assumes "effectOfAdam death"
      "(\<forall> x. effectOfAdam x \<longrightarrow> repairedInChrist x)"
  shows "repairedInChrist death"
  using assms by blast

lemma the_heads_undying_bodily_life_supplies_the_members_pattern_on_the_premise_of_corporate_conformity:
  fixes head person :: "'e"
    and memberOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and bodilyLife :: "'e \<Rightarrow> bool"
  assumes "bodilyLife head"
      "memberOf person head"
      "(\<forall> x y. memberOf x y \<longrightarrow> bodilyLife y \<longrightarrow> bodilyLife x)"
  shows "bodilyLife person"
  using assms by blast

lemma a_complete_good_attained_neither_in_mortal_life_nor_by_a_perpetually_separated_part_requires_the_remaining_embodied_state:
  fixes person :: "'e"
    and needsFulfilment mortalLifeSuffices separationSuffices rises :: "'e \<Rightarrow> bool"
  assumes "needsFulfilment person"
      "(\<forall> p. needsFulfilment p \<longrightarrow> mortalLifeSuffices p \<or> separationSuffices p \<or> rises p)"
      "\<not> mortalLifeSuffices person"
      "\<not> separationSuffices person"
  shows "rises person"
  using assms by blast

lemma persisting_heavenly_substance_is_compatible_with_an_end_to_the_activity_to_which_job_is_read_as_referring:
  fixes earlier later :: "'e"
    and substance activity :: "'e \<Rightarrow> bool"
  assumes "substance earlier \<and> substance later"
      "activity earlier \<and> \<not> activity later"
  shows "(\<exists> t. substance t \<and> \<not> activity t)"
  using assms by blast

lemma recognizing_abrahams_soul_as_a_proper_part_precludes_identifying_the_living_part_with_abraham_as_a_whole:
  fixes soul abraham :: "'e"
    and properPart :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "properPart soul abraham"
      "(\<forall> x. \<not> properPart x x)"
  shows "soul \<noteq> abraham"
  using assms by auto

lemma recompense_is_owed_to_the_composite_if_the_composite_is_the_agent_of_the_work:
  fixes composite soul work :: "'e"
    and performs owed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "performs composite work"
      "(\<forall> p w. performs p w \<longrightarrow> owed p w)"
      "soul \<noteq> composite"
  shows "owed composite work \<and> soul \<noteq> composite"
  using assms by blast

lemma the_hearts_motion_shows_that_imitating_immobility_is_not_a_universal_measure_of_a_creatures_perfection:
  fixes beating resting :: "'e"
    and imitatesStillness alive :: "'e \<Rightarrow> bool"
  assumes "alive beating \<and> \<not> alive resting"
      "imitatesStillness resting"
  shows "\<not> ((\<forall> x. imitatesStillness x \<longrightarrow> alive x))"
  using assms by blast

lemma expiation_of_one_ground_and_persistence_of_the_other_break_the_analogy_of_permanently_imposed_penalties:
  fixes adamic impenitent :: "'e"
    and expiated :: "'e \<Rightarrow> bool"
  assumes "expiated adamic"
      "\<not> expiated impenitent"
  shows "adamic \<noteq> impenitent \<and> \<not> ((\<forall> x. expiated x))"
  using assms by auto

lemma failing_to_rise_for_a_particular_judicial_purpose_excludes_rising_only_if_all_rising_has_that_purpose:
  fixes wicked :: "'e"
    and rises reviewed :: "'e \<Rightarrow> bool"
  assumes "\<not> reviewed wicked"
      "(\<forall> x. rises x \<longrightarrow> reviewed x)"
  shows "\<not> rises wicked"
  using assms by blast

lemma a_particular_assertion_is_compatible_with_universal_scope_whenever_the_domain_has_a_witness:
  fixes witness :: "'e"
    and awakens :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. awakens x)"
  shows "((\<exists> x. awakens x)) \<and> ((\<forall> x. awakens x))"
  using assms by blast

lemma a_grace_based_conformity_rule_would_restrict_rising_to_those_who_have_borne_the_image:
  fixes rises carriesImage good :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. rises x \<longrightarrow> carriesImage x)"
      "(\<forall> x. carriesImage x \<longrightarrow> good x)"
  shows "(\<forall> x. rises x \<longrightarrow> good x)"
  using assms by blast

lemma residual_original_fault_would_imply_continued_death_if_rising_always_signified_remission_of_that_fault:
  fixes person :: "'e"
    and rises remitted :: "'e \<Rightarrow> bool"
  assumes "\<not> remitted person"
      "(\<forall> x. rises x \<longrightarrow> remitted x)"
  shows "\<not> rises person"
  using assms by blast

lemma equating_grace_received_by_regeneration_with_the_ground_of_every_resurrection_would_exclude_some_who_die_before_birth:
  fixes child :: "'e"
    and regenerated rises :: "'e \<Rightarrow> bool"
  assumes "\<not> regenerated child"
      "(\<forall> x. rises x \<longrightarrow> regenerated x)"
  shows "\<not> rises child"
  using assms by blast

lemma the_universal_call_and_its_vivifying_effect_in_john_extend_the_conclusion_to_every_person_within_its_stated_scope:
  fixes inTomb hears lives :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. inTomb x \<longrightarrow> hears x)"
      "(\<forall> x. hears x \<longrightarrow> lives x)"
  shows "(\<forall> x. inTomb x \<longrightarrow> lives x)"
  using assms by blast

lemma the_articles_vulgate_reading_of_we_shall_all_rise_excludes_an_exception_inside_its_scope:
  fixes person :: "'e"
    and included rises :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. included x \<longrightarrow> rises x)"
      "included person"
  shows "rises person"
  using assms by blast

lemma an_exhaustive_classification_by_due_recompense_yields_universal_rising_on_the_stated_prerequisite:
  fixes dueReward duePenalty rises :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. dueReward x \<or> duePenalty x)"
      "(\<forall> x. (dueReward x \<or> duePenalty x) \<longrightarrow> rises x)"
  shows "(\<forall> x. rises x)"
  using assms by blast

lemma the_same_argument_from_the_whole_persons_end_extends_to_every_human_when_its_premises_belong_to_the_species:
  fixes human needsFulfilment mortalLifeSuffices separationSuffices rises :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. human x \<longrightarrow> needsFulfilment x)"
      "(\<forall> p. needsFulfilment p \<longrightarrow> mortalLifeSuffices p \<or> separationSuffices p \<or> rises p)"
      "(\<forall> x. human x \<longrightarrow> \<not> mortalLifeSuffices x)"
      "(\<forall> x. human x \<longrightarrow> \<not> separationSuffices x)"
  shows "(\<forall> x. human x \<longrightarrow> rises x)"
  proof (intro allI impI)
    fix x assume h: "human x"
    have need: "needsFulfilment x" and limit: "\<not> mortalLifeSuffices x" and part: "\<not> separationSuffices x" using assms(1,3,4) h by blast+
    show "rises x" using a_complete_good_attained_neither_in_mortal_life_nor_by_a_perpetually_separated_part_requires_the_remaining_embodied_state[OF need assms(2) limit part] .
  qed

lemma someone_can_rise_bodily_without_a_new_scrutiny_where_a_prior_judgment_already_settles_the_matter:
  fixes person :: "'e"
    and bodilyRises judgedAgain :: "'e \<Rightarrow> bool"
  assumes "bodilyRises person \<and> \<not> judgedAgain person"
  shows "\<not> ((\<forall> x. bodilyRises x \<longrightarrow> judgedAgain x))"
  using assms by blast

lemma using_awakening_for_a_sensible_experience_gives_a_narrower_predicate_than_bodily_rising:
  fixes child :: "'e"
    and rises feelsPenaltyOrGlory :: "'e \<Rightarrow> bool"
  assumes "rises child \<and> \<not> feelsPenaltyOrGlory child"
  shows "\<not> ((\<forall> x. rises x \<longrightarrow> feelsPenaltyOrGlory x))"
  using assms by blast

lemma the_same_repair_of_natural_life_can_extend_to_two_people_without_the_same_likeness_in_glory:
  fixes just unjust :: "'e"
    and naturalRepair glory :: "'e \<Rightarrow> bool"
  assumes "naturalRepair just \<and> naturalRepair unjust"
      "glory just \<and> \<not> glory unjust"
  shows "((\<exists> x. naturalRepair x \<and> glory x)) \<and> ((\<exists> x. naturalRepair x \<and> \<not> glory x))"
  using assms by blast

lemma having_undergone_death_completes_a_penalty_of_dying_without_entailing_a_penalty_of_remaining_dead:
  fixes person :: "'e"
    and died remainsDead :: "'e \<Rightarrow> bool"
  assumes "died person"
      "\<not> remainsDead person"
  shows "\<not> ((\<forall> x. died x \<longrightarrow> remainsDead x))"
  using assms by blast

lemma sharing_the_nature_assumed_in_the_incarnation_can_supply_the_ground_of_rising_without_individual_regeneration:
  fixes child :: "'e"
    and sharesNature regenerated rises :: "'e \<Rightarrow> bool"
  assumes "sharesNature child"
      "\<not> regenerated child"
      "(\<forall> x. sharesNature x \<longrightarrow> rises x)"
  shows "rises child \<and> \<not> regenerated child"
  using assms by blast

end
