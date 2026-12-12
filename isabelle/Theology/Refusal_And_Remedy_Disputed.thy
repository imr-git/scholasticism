theory Refusal_And_Remedy_Disputed
  imports Objects_Of_Injurious_Speech_Disputed Faith_Impenitence
begin

lemma the_narrow_sense_of_blasphemy_cannot_exhaust_deliberate_wrongdoing:
  fixes deliberate blasphemousSpeech offenseInNarrowSense :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "deliberate deed"
    "\<not> blasphemousSpeech deed"
    "\<forall> a. offenseInNarrowSense a \<longrightarrow> blasphemousSpeech a"
  shows "\<not> (\<forall> a. deliberate a \<longrightarrow> offenseInNarrowSense a)"
  using assms by blast

lemma distinct_opposing_terms_challenge_an_identification_under_a_fixed_relation_of_opposition:
  fixes opposite :: "'k \<Rightarrow> 'k"
    and againstSpirit againstSon deliberate deficient :: "'k"
  assumes "opposite againstSpirit = againstSon"
    "opposite deliberate = deficient"
    "againstSon \<noteq> deficient"
  shows "againstSpirit \<noteq> deliberate"
  using assms by metis

lemma a_condition_shared_across_different_species_does_not_pick_out_one_of_them:
  fixes kind :: "'a \<Rightarrow> 'k"
    and deliberate :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "deliberate first \<and> deliberate second"
    "kind first \<noteq> kind second"
  shows "\<not> (\<exists> k. \<forall> a. deliberate a \<longrightarrow> kind a = k)"
  using assms by metis

lemma lombards_description_classifies_delight_in_evil_for_its_own_sake_under_two_descriptions:
  fixes delightsInWrong deliberate againstSpirit :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "delightsInWrong choice"
    "\<forall> a. delightsInWrong a \<longrightarrow> againstSpirit a"
    "\<forall> a. delightsInWrong a \<longrightarrow> deliberate a"
  shows "\<exists> a. againstSpirit a \<and> deliberate a"
  using assms by blast

lemma an_act_signifying_contempt_can_extend_blasphemy_beyond_spoken_words:
  fixes enactsContempt spoken blasphemyInExtendedSense :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "enactsContempt deed"
    "\<not> spoken deed"
    "\<forall> a. enactsContempt a \<longrightarrow> blasphemyInExtendedSense a"
  shows "\<not> (\<forall> a. blasphemyInExtendedSense a \<longrightarrow> spoken a)"
  using assms by blast

lemma the_christological_reading_connects_two_sources_of_fault_with_the_power_and_wisdom_ascribed_to_the_son:
  fixes ignorance weakness againstWisdom againstPower withinChristologicalReading :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. ignorance a \<longrightarrow> againstWisdom a"
    "\<forall> a. weakness a \<longrightarrow> againstPower a"
    "\<forall> a. againstWisdom a \<or> againstPower a \<longrightarrow> withinChristologicalReading a"
  shows "\<forall> a. ignorance a \<or> weakness a \<longrightarrow> withinChristologicalReading a"
  using assms by blast

lemma a_contemptuous_rejection_of_a_particular_gift_has_a_specific_object:
  fixes restrains rejects :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and choiceUnrestrainedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
    and act :: "'a"
  assumes "restrains gift act"
    "rejects gift act"
    "\<forall> g a. restrains g a \<longrightarrow> rejects g a \<longrightarrow> choiceUnrestrainedBy a g"
  shows "\<exists> g. restrains g act \<and> choiceUnrestrainedBy act g"
  using assms by (rule contempt_can_remove_a_restraint_given_by_the_spirit)

lemma the_unbelief_objection_requires_a_transition_from_rejecting_mercy_to_denying_it:
  fixes despair rejectsMercy deniesMercy unbelief :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. despair a \<longrightarrow> rejectsMercy a"
    "\<forall> a. rejectsMercy a \<longrightarrow> deniesMercy a"
    "\<forall> a. deniesMercy a \<longrightarrow> unbelief a"
  shows "\<forall> a. despair a \<longrightarrow> unbelief a"
  using assms by blast

lemma the_same_faith_can_concern_an_event_under_distinct_temporal_relations:
  fixes objectOf :: "'b \<Rightarrow> 'e"
    and beforeBirth afterBirth :: "'b"
    and birth :: "'e"
    and anticipates :: "'b \<Rightarrow> bool"
  assumes "objectOf beforeBirth = birth"
    "objectOf afterBirth = birth"
    "anticipates beforeBirth \<and> \<not> anticipates afterBirth"
  shows "\<exists> x y. objectOf x = objectOf y \<and> anticipates x \<and> \<not> anticipates y"
  using assms by metis

lemma an_exclusive_principle_of_attribution_would_give_the_objection_from_john_its_force:
  fixes givenThroughChrist attributedOnlyToSon attributedToSpirit :: "'g \<Rightarrow> bool"
    and grace :: "'g"
  assumes "givenThroughChrist grace"
    "\<forall> g. givenThroughChrist g \<longrightarrow> attributedOnlyToSon g"
    "\<forall> g. attributedOnlyToSon g \<longrightarrow> \<not> attributedToSpirit g"
  shows "\<not> attributedToSpirit grace"
  using assms by blast

lemma an_unclassified_instance_would_refute_the_completeness_of_the_sixfold_division:
  fixes againstSpirit :: "'a \<Rightarrow> bool"
    and fallsUnder :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and enumerated :: "'k \<Rightarrow> bool"
    and refusal :: "'a"
  assumes "againstSpirit refusal"
    "\<forall> k. enumerated k \<longrightarrow> \<not> fallsUnder refusal k"
  shows "\<not> (\<forall> a. againstSpirit a \<longrightarrow> (\<exists> k. enumerated k \<and> fallsUnder a k))"
  using assms by blast

lemma the_augustinian_testimonies_supply_instances_under_different_descriptions:
  fixes despairsOfPardon presumesWithoutMerit againstSpirit :: "'p \<Rightarrow> bool"
    and despairing presumptuous :: "'p"
  assumes "despairsOfPardon despairing"
    "presumesWithoutMerit presumptuous"
    "\<forall> x. despairsOfPardon x \<longrightarrow> againstSpirit x"
    "\<forall> x. presumesWithoutMerit x \<longrightarrow> againstSpirit x"
  shows "(\<exists> x. despairsOfPardon x \<and> againstSpirit x) \<and> (\<exists> x. presumesWithoutMerit x \<and> againstSpirit x)"
  using assms by blast

lemma contempt_is_compatible_with_continued_assent_to_the_truth_rejected_in_practice:
  fixes assentsToMercy despairs :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "assentsToMercy person"
    "despairs person"
  shows "\<not> (\<forall> p. despairs p \<longrightarrow> \<not> assentsToMercy p)"
  using assms by blast

lemma resolving_never_to_repent_and_resolving_to_persist_have_distinct_formal_objects:
  fixes objectOf :: "'r \<Rightarrow> 'o"
    and impenitence obstinacy :: "'r"
    and repentance persistence :: "'o"
  assumes "objectOf impenitence = repentance"
    "objectOf obstinacy = persistence"
    "repentance \<noteq> persistence"
  shows "impenitence \<noteq> obstinacy"
  using assms by metis

lemma a_gift_can_be_given_by_christ_through_the_holy_spirit:
  fixes givenByChrist throughSpirit :: "'g \<Rightarrow> bool"
    and grace :: "'g"
  assumes "givenByChrist grace"
    "throughSpirit grace"
  shows "\<not> (\<forall> g. givenByChrist g \<longrightarrow> \<not> throughSpirit g)"
  using assms by blast

lemma the_three_apparent_additions_are_covered_if_each_refers_to_an_existing_species:
  fixes refusal simulation schism obstinacy impenitence envy :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "refusal act \<or> simulation act \<or> schism act"
    "\<forall> a. refusal a \<longrightarrow> obstinacy a"
    "\<forall> a. simulation a \<longrightarrow> impenitence a"
    "\<forall> a. schism a \<longrightarrow> envy a"
  shows "obstinacy act \<or> impenitence act \<or> envy act"
  using assms by blast

lemma augustines_precept_against_despair_conflicts_with_treating_a_living_person_as_beyond_every_hope:
  fixes living shouldDespair absolutelyIrremissible :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "living person"
    "\<forall> p. living p \<longrightarrow> \<not> shouldDespair p"
    "\<forall> p. absolutelyIrremissible p \<longrightarrow> shouldDespair p"
  shows "\<not> absolutelyIrremissible person"
  using assms by blast

lemma the_image_of_the_omnipotent_physician_denies_an_absolute_limit_on_divine_healing:
  fixes fault healable absolutelyUnremissible :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. fault f \<longrightarrow> healable f"
    "\<forall> f. absolutelyUnremissible f \<longrightarrow> \<not> healable f"
  shows "\<forall> f. fault f \<longrightarrow> \<not> absolutelyUnremissible f"
  using assms by blast

lemma a_fall_from_good_supports_the_return_argument_only_with_a_symmetry_premise:
  fixes canMove :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and good evil :: "'s"
  assumes "canMove good evil"
    "\<forall> x y. canMove x y \<longrightarrow> canMove y x"
  shows "canMove evil good"
  using assms by blast

lemma matthews_two_temporal_clauses_exhaust_a_two_period_reading:
  fixes thisAge nextAge :: "'t"
    and remission :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. t = thisAge \<or> t = nextAge"
    "\<not> remission thisAge"
    "\<not> remission nextAge"
  shows "\<not> (\<exists> t. remission t)"
  using assms by metis

lemma a_description_of_present_distrust_does_not_make_despair_for_a_living_person_appropriate:
  fixes living markedByDistrust mayReceiveMercy beyondHope :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "markedByDistrust person"
    "living person"
    "\<forall> p. living p \<longrightarrow> mayReceiveMercy p"
    "\<forall> p. mayReceiveMercy p \<longrightarrow> \<not> beyondHope p"
  shows "markedByDistrust person \<and> \<not> beyondHope person"
  using assms by blast

lemma a_case_of_divine_healing_can_coexist_with_the_loss_of_an_ordinary_remedy:
  fixes ordinaryReturn remedyAvailable healedByGod :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. ordinaryReturn p \<longrightarrow> remedyAvailable p"
    "\<not> remedyAvailable person"
    "healedByGod person"
  shows "\<not> ordinaryReturn person \<and> healedByGod person"
  using assms by (rule removing_an_ordinary_remedy_leaves_extraordinary_healing_open)

lemma mutability_of_the_will_is_compatible_with_the_loss_of_a_means_of_return:
  fixes changeable hasMeans returnsByOwnMeans :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "changeable person"
    "\<not> hasMeans person"
    "\<forall> p. returnsByOwnMeans p \<longrightarrow> hasMeans p"
  shows "changeable person \<and> \<not> returnsByOwnMeans person"
  using assms by blast

lemma the_progression_objection_requires_a_universal_rule_about_prior_lesser_faults:
  fixes ofGravestKind earlierLesserFault :: "'a \<Rightarrow> bool"
    and offense :: "'a"
  assumes "ofGravestKind offense"
    "\<forall> a. ofGravestKind a \<longrightarrow> earlierLesserFault a"
  shows "earlierLesserFault offense"
  using assms by blast

lemma the_aristotelian_objection_is_valid_for_action_in_the_manner_of_an_acquired_unjust_person:
  fixes deliberate fromUnjustHabit earlierActs :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. deliberate a \<longrightarrow> fromUnjustHabit a"
    "\<forall> a. fromUnjustHabit a \<longrightarrow> earlierActs a"
  shows "\<forall> a. deliberate a \<longrightarrow> earlierActs a"
  using assms by blast

lemma the_backward_looking_object_of_repentance_requires_an_earlier_fault_when_transferred_to_impenitence:
  fixes impenitent :: "'p \<Rightarrow> bool"
    and concernedWithEarlierFault :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and earlierFault :: "'a \<Rightarrow> bool"
  assumes "\<forall> p. impenitent p \<longrightarrow> (\<exists> a. concernedWithEarlierFault p a)"
    "\<forall> p a. concernedWithEarlierFault p a \<longrightarrow> earlierFault a"
  shows "\<forall> p. impenitent p \<longrightarrow> (\<exists> a. earlierFault a)"
  using assms by blast

lemma the_analogy_of_a_sudden_change_depends_on_an_explicit_parity_between_opposed_changes:
  fixes suddenPossible :: "'c \<Rightarrow> bool"
    and opposed :: "'c \<Rightarrow> 'c"
    and enrichment graveFall :: "'c"
  assumes "suddenPossible enrichment"
    "\<forall> c. suddenPossible c \<longrightarrow> suddenPossible (opposed c)"
    "opposed enrichment = graveFall"
  shows "suddenPossible graveFall"
  using assms by metis

lemma initial_position_in_a_persons_history_does_not_fix_the_kind_of_the_act:
  fixes initialAct :: "'p \<Rightarrow> 'a"
    and kind :: "'a \<Rightarrow> 'k"
    and first second :: "'p"
  assumes "kind (initialAct first) \<noteq> kind (initialAct second)"
  shows "\<not> (\<exists> k. \<forall> p. kind (initialAct p) = k)"
  using assms by metis

lemma limiting_the_habit_argument_to_acquired_vice_preserves_a_distinct_source_for_a_first_fault:
  fixes fromAcquiredVice hadPriorActs contempt :: "'a \<Rightarrow> bool"
    and firstFault :: "'a"
  assumes "\<not> hadPriorActs firstFault"
    "\<forall> a. fromAcquiredVice a \<longrightarrow> hadPriorActs a"
    "contempt firstFault"
  shows "contempt firstFault \<and> \<not> fromAcquiredVice firstFault"
  using assms by (rule a_first_act_cannot_issue_from_a_habit_formed_by_prior_acts)

lemma a_conditional_resolution_can_be_made_before_the_fault_that_it_concerns:
  fixes hasPastFault resolvesAgainstFutureRepentance :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> hasPastFault person"
    "resolvesAgainstFutureRepentance person"
  shows "\<not> (\<forall> p. resolvesAgainstFutureRepentance p \<longrightarrow> hasPastFault p)"
  using assms by blast

end
