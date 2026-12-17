theory Aquinas_TheSensationOfAnIntactBodyAndTheDrawingOfAdamsRib
  imports Aquinas_AdamsConditionalPreservationAndTheHealthOfTheRisenBody
begin

lemma an_act_of_sensation_establishes_receptivity_in_the_broad_sense_without_showing_any_injury_to_the_recipient:
  fixes seeing :: "'event"
    and senses receives harms :: "'event \<Rightarrow> bool"
  assumes "senses seeing \<and> \<not> harms seeing"
    "\<forall> e. senses e \<longrightarrow> receives e"
  shows "(receives seeing \<and> \<not> harms seeing) \<and> \<not> (\<forall> e. receives e \<longrightarrow> harms e)"
  using assms by blast

lemma the_sleep_sent_to_adam_is_a_bodily_change_without_an_inference_from_sleep_to_bodily_defect:
  fixes deepSleep :: "'event"
    and sleep change departsFromOrder :: "'event \<Rightarrow> bool"
  assumes "sleep deepSleep"
    "\<forall> e. sleep e \<longrightarrow> change e"
    "\<forall> e. sleep e \<longrightarrow> \<not> departsFromOrder e"
  shows "(change deepSleep \<and> \<not> departsFromOrder deepSleep) \<and> \<not> (\<forall> e. change e \<longrightarrow> departsFromOrder e)"
  using assms by blast

lemma a_rib_removed_in_forming_the_first_woman_is_a_counterexample_to_the_claim_that_every_removed_part_is_due_to_individual_integrity:
  fixes rib :: "'part"
    and retained essential generative :: "'part \<Rightarrow> bool"
  assumes "\<not> retained rib"
    "generative rib"
    "\<forall> p. essential p \<longrightarrow> retained p"
  shows "(generative rib \<and> \<not> essential rib) \<and> \<not> (\<forall> p. \<not> retained p \<longrightarrow> essential p)"
  using the_loss_of_something_needed_for_generation_can_leave_every_requirement_for_individual_integrity_satisfied[where rib=rib and retained=retained and essential=essential and generative=generative, OF assms] assms by blast

lemma the_possible_injury_to_a_soft_body_on_impact_does_not_entail_the_occurrence_of_an_unavoided_impact:
  fixes hazard :: "'encounter"
    and wouldInjure impacts hurts :: "'encounter \<Rightarrow> bool"
  assumes "wouldInjure hazard"
    "\<not> impacts hazard"
    "\<forall> e. hurts e \<longrightarrow> impacts e"
  shows "(wouldInjure hazard \<and> \<not> hurts hazard) \<and> \<not> (\<forall> e. wouldInjure e \<longrightarrow> hurts e)"
  using assms by blast

lemma an_intensifiable_destructive_change_is_excluded_only_given_a_degree_that_would_dissolve_the_subject:
  fixes injury :: "'course"
    and possible :: "'course \<Rightarrow> bool"
    and destructive :: "'course \<Rightarrow> bool"
    and reachesThreshold :: "'course \<Rightarrow> bool"
  assumes "possible injury \<longrightarrow> (\<exists> c. possible c \<and> reachesThreshold c)"
    "\<forall> c. reachesThreshold c \<longrightarrow> destructive c"
    "\<forall> c. possible c \<longrightarrow> \<not> destructive c"
  shows "\<not> possible injury \<and> \<not> (\<exists> c. possible c \<and> reachesThreshold c)"
  using assms by blast

lemma perfection_received_in_sensing_can_coexist_with_prevention_of_any_harm_in_the_state_of_innocence:
  fixes original :: "'state"
    and perceives changes harms safeguarded :: "'state \<Rightarrow> bool"
  assumes "perceives original"
    "\<forall> t. perceives t \<longrightarrow> changes t"
    "safeguarded original"
    "\<forall> t. safeguarded t \<longrightarrow> \<not> harms t"
  shows "(changes original \<and> \<not> harms original) \<and> \<not> (\<forall> t. changes t \<longrightarrow> harms t)"
  using life_can_receive_perfections_without_suffering_harm[where state=original and senses=perceives and changes=changes and harms=harms and preventsHarm=safeguarded, OF assms] by blast

lemma the_single_reply_to_the_first_two_arguments_places_both_sensing_and_sleeping_among_changes_ordered_to_natural_good:
  fixes sight sleep :: "'event"
    and received beneficial displaced :: "'event \<Rightarrow> bool"
  assumes "received sight \<and> received sleep"
    "beneficial sight \<and> beneficial sleep"
    "\<forall> e. beneficial e \<longrightarrow> \<not> displaced e"
  shows "(received sight \<and> \<not> displaced sight) \<and> (received sleep \<and> \<not> displaced sleep) \<and> \<not> (\<forall> e. received e \<longrightarrow> displaced e)"
  using assms by blast

lemma the_separation_of_seed_and_the_removal_of_the_rib_refer_to_generation_without_proving_an_injury_to_adams_individual_nature:
  fixes seed rib :: "'event"
    and separates painless possibleWithoutPain :: "'event \<Rightarrow> bool"
  assumes "separates seed \<and> painless seed"
    "\<forall> e. painless e \<longrightarrow> possibleWithoutPain e"
    "possibleWithoutPain seed \<longrightarrow> possibleWithoutPain rib"
  shows "possibleWithoutPain rib \<and> \<not> (\<forall> e. separates e \<longrightarrow> \<not> painless e)"
  using the_painless_example_of_a_generative_separation_blocks_the_claim_that_separation_as_such_always_hurts[where seed=seed and removal=rib and separation=separates and painless=painless and canBePainless=possibleWithoutPain, OF assms] by blast

lemma reason_avoids_foreseen_dangers_and_providence_excludes_unforeseen_harm_under_two_distinct_premises:
  fixes threatens foreseen avoided harms :: "'encounter \<Rightarrow> bool"
  assumes "\<forall> e. threatens e \<longrightarrow> foreseen e \<longrightarrow> avoided e"
    "\<forall> e. avoided e \<longrightarrow> \<not> harms e"
    "\<forall> e. threatens e \<longrightarrow> \<not> foreseen e \<longrightarrow> \<not> harms e"
  shows "\<forall> e. threatens e \<longrightarrow> \<not> harms e"
  using assms by blast

end
