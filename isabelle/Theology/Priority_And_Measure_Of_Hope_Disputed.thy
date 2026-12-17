theory Priority_And_Measure_Of_Hope_Disputed
  imports Ends_And_Objects_Of_Hope_Disputed
begin

lemma including_secondary_goods_would_exclude_hope_only_under_an_exclusive_object_test:
  fixes hopedFor :: "'g \<Rightarrow> bool"
    and god other :: "'g"
    and theological :: "bool"
  assumes "hopedFor other"
    "other \<noteq> god"
    "theological \<longrightarrow> (\<forall> g. hopedFor g \<longrightarrow> g = god)"
  shows "\<not> theological"
  using assms by blast

lemma the_mean_objection_needs_the_same_kind_of_mean_in_both_its_premises:
  fixes betweenTwoVices theological :: "'v \<Rightarrow> bool"
    and hope :: "'v"
  assumes "betweenTwoVices hope"
    "\<forall> v. theological v \<longrightarrow> \<not> betweenTwoVices v"
  shows "\<not> theological hope"
  using assms by blast

lemma sharing_the_description_expectation_with_longsuffering_does_not_classify_hope_without_a_uniqueness_rule:
  fixes involvesExpectation belongsToLongsuffering moral :: "'v \<Rightarrow> bool"
    and hope :: "'v"
  assumes "involvesExpectation hope"
    "\<forall> v. involvesExpectation v \<longrightarrow> belongsToLongsuffering v"
    "\<forall> v. belongsToLongsuffering v \<longrightarrow> moral v"
  shows "moral hope"
  using assms by blast

lemma the_appeal_to_magnanimity_transfers_an_attribution_by_way_of_arduousness:
  fixes arduousAim magnanimousAct :: "'a \<Rightarrow> bool"
    and actOfHope :: "'a"
  assumes "arduousAim actOfHope"
    "\<forall> a. arduousAim a \<longrightarrow> magnanimousAct a"
  shows "magnanimousAct actOfHope"
  using assms by blast

lemma the_pauline_enumeration_supports_classification_given_its_common_theological_kind:
  fixes includedInTriad theological :: "'v \<Rightarrow> bool"
    and hope :: "'v"
  assumes "includedInTriad hope"
    "\<forall> v. includedInTriad v \<longrightarrow> theological v"
  shows "theological hope"
  using assms by blast

lemma secondary_goods_can_be_referred_to_the_same_divine_end_and_source_of_aid:
  fixes expected :: "'g \<Rightarrow> bool"
    and orderedTo obtainedThrough :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and god good :: "'g"
  assumes "expected good"
    "\<forall> g. expected g \<longrightarrow> orderedTo g god"
    "\<forall> g. expected g \<longrightarrow> obtainedThrough g god"
  shows "\<exists> x. orderedTo good x \<and> obtainedThrough good x"
  using assms by blast

lemma the_measure_of_a_requested_good_can_fail_while_reliance_on_the_first_rule_remains_apt:
  fixes reliesOnGod expectsDisproportionateGood warrantedExpectation :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "reliesOnGod episode"
    "expectsDisproportionateGood episode"
    "\<forall> a. expectsDisproportionateGood a \<longrightarrow> \<not> warrantedExpectation a"
  shows "\<not> (\<forall> a. reliesOnGod a \<longrightarrow> warrantedExpectation a)"
  using assms by blast

lemma reliance_on_a_helpers_action_does_not_require_a_long_delay:
  fixes reliesOnAid lengthilyDelayed awaitsThroughHope :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "reliesOnAid episode"
    "\<not> lengthilyDelayed episode"
    "\<forall> a. reliesOnAid a \<longrightarrow> awaitsThroughHope a"
  shows "\<not> (\<forall> a. awaitsThroughHope a \<longrightarrow> lengthilyDelayed a)"
  using assms by blast

lemma an_arduous_good_attainable_with_help_may_exceed_what_the_agent_can_do_unaided:
  fixes arduous attainableWithAid withinOwnPower :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "arduous good"
    "attainableWithAid good"
    "\<not> withinOwnPower good"
  shows "\<not> (\<forall> g. arduous g \<longrightarrow> attainableWithAid g \<longrightarrow> withinOwnPower g)"
  using assms by blast

lemma the_objection_identifying_the_virtues_from_one_object_supposes_that_the_object_determines_the_habit_uniquely:
  fixes objectOf :: "'v \<Rightarrow> 'g"
    and hope faith :: "'v"
  assumes "objectOf hope = objectOf faith"
    "\<forall> x y. objectOf x = objectOf y \<longrightarrow> x = y"
  shows "hope = faith"
  using assms by blast

lemma mention_of_expectation_in_the_creed_requires_an_extra_step_to_make_expectation_a_proper_act_of_faith:
  fixes namedInCreed properToFaith properToHope :: "'a \<Rightarrow> bool"
    and expectation :: "'a"
  assumes "namedInCreed expectation"
    "\<forall> a. namedInCreed a \<longrightarrow> properToFaith a"
    "properToHope expectation"
  shows "\<exists> a. properToHope a \<and> properToFaith a"
  using assms by blast

lemma the_identification_of_hope_with_charity_requires_uniqueness_for_every_movement_toward_god:
  fixes tendsToGod :: "'v \<Rightarrow> bool"
    and hope charity :: "'v"
  assumes "tendsToGod hope"
    "\<forall> v. tendsToGod v \<longrightarrow> v = charity"
  shows "hope = charity"
  using assms by blast

lemma counting_three_distinct_virtues_excludes_collapsing_the_entries_for_faith_and_hope:
  fixes placeInCount :: "'v \<Rightarrow> 'n"
    and hope faith :: "'v"
    and hopePlace faithPlace :: "'n"
  assumes "placeInCount hope = hopePlace"
    "placeInCount faith = faithPlace"
    "hopePlace \<noteq> faithPlace"
  shows "hope \<noteq> faith"
  using assms by metis

lemma a_distinction_of_formal_aspects_suffices_for_distinct_habits_with_one_divine_object:
  fixes objectOf :: "'v \<Rightarrow> 'g"
    and mode :: "'v \<Rightarrow> 'm"
    and faith hope :: "'v"
  assumes "objectOf faith = objectOf hope"
    "mode faith \<noteq> mode hope"
  shows "objectOf faith = objectOf hope \<and> faith \<noteq> hope"
  using assms by (rule a_common_divine_object_allows_distinct_modes_of_adherence)

lemma the_expression_of_hope_can_manifest_a_prior_belief_in_a_promised_good:
  fixes hopes apprehendsPossibility believesPromise :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "hopes speaker"
    "\<forall> p. hopes p \<longrightarrow> apprehendsPossibility p"
    "\<forall> p. apprehendsPossibility p \<longrightarrow> believesPromise p"
  shows "believesPromise speaker"
  using assms by (rule hope_for_an_unseen_end_presupposes_belief_in_its_possibility)

lemma a_distinction_between_reliance_for_an_end_and_union_of_affection_distinguishes_hope_from_charity:
  fixes mode :: "'v \<Rightarrow> 'm"
    and hope charity :: "'v"
    and reliesForEnd unionOfAffection :: "'m"
  assumes "mode hope = reliesForEnd"
    "mode charity = unionOfAffection"
    "reliesForEnd \<noteq> unionOfAffection"
  shows "hope \<noteq> charity"
  using assms by metis

lemma the_psalm_gloss_entails_prior_hope_if_entry_means_a_prerequisite_for_the_habit_of_faith:
  fixes entryInto precedes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope faith :: "'v"
  assumes "entryInto hope faith"
    "\<forall> x y. entryInto x y \<longrightarrow> precedes x y"
  shows "precedes hope faith"
  using assms by blast

lemma the_appeal_to_the_definition_in_hebrews_requires_the_priority_of_every_term_mentioned:
  fixes mentionedInDefinition priorTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope faith :: "'v"
  assumes "mentionedInDefinition hope faith"
    "\<forall> x y. mentionedInDefinition x y \<longrightarrow> priorTo x y"
  shows "priorTo hope faith"
  using assms by blast

lemma the_inference_from_pauls_ploughman_to_every_meritorious_act_uses_a_generalization:
  fixes meritorious hasPriorHope :: "'a \<Rightarrow> bool"
    and actOfFaith :: "'a"
  assumes "meritorious actOfFaith"
    "\<forall> a. meritorious a \<longrightarrow> hasPriorHope a"
  shows "hasPriorHope actOfFaith"
  using assms by blast

lemma the_allegorical_reading_of_abraham_and_isaac_transfers_the_order_of_generation_to_faith_and_hope:
  fixes signifies :: "'p \<Rightarrow> 'v"
    and begets :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and givesRiseTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and abraham isaac :: "'p"
    and faith hope :: "'v"
  assumes "begets abraham isaac"
    "signifies abraham = faith"
    "signifies isaac = hope"
    "\<forall> p q. begets p q \<longrightarrow> givesRiseTo (signifies p) (signifies q)"
  shows "givesRiseTo faith hope"
  using assms by metis

lemma entry_into_the_vision_of_a_believed_good_is_distinct_from_prior_acquisition_of_belief:
  fixes alreadyBelieves strengthenedByHope beginsBeliefOnlyAfterHope :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "alreadyBelieves pilgrim"
    "strengthenedByHope pilgrim"
    "\<forall> p. alreadyBelieves p \<longrightarrow> \<not> beginsBeliefOnlyAfterHope p"
  shows "\<exists> p. strengthenedByHope p \<and> \<not> beginsBeliefOnlyAfterHope p"
  using assms by blast

lemma a_later_consequence_can_designate_an_unseen_object_in_an_explanation:
  fixes designatesInAccount follows :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope faith :: "'v"
  assumes "designatesInAccount hope faith"
    "follows hope faith"
    "\<forall> x y. follows x y \<longrightarrow> \<not> follows y x"
  shows "\<not> (\<forall> x y. designatesInAccount x y \<longrightarrow> follows y x)"
  using assms by blast

lemma a_concomitant_hope_supplies_an_alternative_to_a_preceding_hope:
  fixes meritorious hasConcomitantHope hasPrecedingHope :: "'a \<Rightarrow> bool"
    and firstAct :: "'a"
  assumes "meritorious firstAct"
    "hasConcomitantHope firstAct"
    "\<not> hasPrecedingHope firstAct"
  shows "hasConcomitantHope firstAct \<and> \<not> (\<forall> a. meritorious a \<longrightarrow> hasPrecedingHope a)"
  using assms by blast

lemma reading_ambroses_sequence_as_a_single_transitive_order_places_faith_before_hope_through_charity:
  fixes precedes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith charity hope :: "'v"
  assumes "precedes faith charity"
    "precedes charity hope"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes faith hope \<and> precedes charity hope"
  using assms by blast

lemma extending_augustines_origin_of_good_affects_to_every_act_of_hope_places_it_under_charity:
  fixes actOfHope goodAffect arisesFromCharity :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. actOfHope a \<longrightarrow> goodAffect a"
    "\<forall> a. goodAffect a \<longrightarrow> arisesFromCharity a"
  shows "\<forall> a. actOfHope a \<longrightarrow> arisesFromCharity a"
  using assms by blast

lemma lombards_order_of_merit_places_charity_before_hope_if_applied_to_an_unqualified_hope:
  fixes priorTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity merit hope :: "'v"
  assumes "priorTo charity merit"
    "priorTo merit hope"
    "\<forall> x y z. priorTo x y \<longrightarrow> priorTo y z \<longrightarrow> priorTo x z"
  shows "priorTo charity hope"
  using assms by blast

lemma the_gloss_on_a_good_conscience_yields_hope_as_disposing_toward_charity:
  fixes disposesTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and goodConscience hope charity :: "'v"
  assumes "disposesTo goodConscience charity"
    "goodConscience = hope"
  shows "disposesTo hope charity"
  using assms by metis

lemma the_answer_to_ambrose_distinguishes_order_of_generation_from_perfection_by_charity:
  fixes disposesTo perfects :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope charity :: "'v"
  assumes "disposesTo hope charity"
    "perfects charity hope"
    "\<forall> v. \<not> disposesTo v v"
  shows "hope \<noteq> charity \<and> perfects charity hope"
  using assms by (rule order_of_origin_and_order_of_perfection_can_run_in_reverse)

lemma loving_the_good_expected_need_not_amount_to_the_love_of_a_friend:
  fixes hopesForGood lovesExpectedGood asksAsFriend formed :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "hopesForGood episode"
    "\<forall> a. hopesForGood a \<longrightarrow> lovesExpectedGood a"
    "\<not> formed episode"
    "\<forall> a. asksAsFriend a \<longrightarrow> formed a"
  shows "lovesExpectedGood episode \<and> \<not> asksAsFriend episode"
  using assms by blast

lemma lombards_priority_can_hold_for_formed_hope_without_becoming_a_priority_for_every_hope:
  fixes hope formed hasPriorCharity :: "'a \<Rightarrow> bool"
    and early :: "'a"
  assumes "hope early"
    "\<not> hasPriorCharity early"
    "\<forall> a. formed a \<longrightarrow> hasPriorCharity a"
  shows "\<not> formed early \<and> \<not> (\<forall> a. hope a \<longrightarrow> hasPriorCharity a)"
  using assms by blast

end
