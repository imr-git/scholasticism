import Scholasticism.Aquinas.EndsAndObjectsOfHopeDisputed

namespace Aquinas.PriorityAndMeasureOfHopeDisputed

/-- II-II.17.5, arg. 1. The objection treats a theological virtue as having God for its only object in every respect and points to other goods one hopes to obtain from God. -/
theorem including_secondary_goods_would_exclude_hope_only_under_an_exclusive_object_test
    {G : Type}
    (hopedFor : G → Prop)
    (god other : G)
    (theological : Prop)
    (secondaryGood : hopedFor other)
    (distinctGood : other ≠ god)
    (exclusivity : theological → ∀ g, hopedFor g → g = god) :
    ¬ theological := fun h => distinctGood (exclusivity h other secondaryGood)

/-- II-II.17.5, arg. 2. The objection uses the place of hope between presumption and despair together with its characterization of a theological virtue. -/
theorem the_mean_objection_needs_the_same_kind_of_mean_in_both_its_premises
    {V : Type}
    (betweenTwoVices theological : V → Prop)
    (hope : V)
    (twoExcesses : betweenTwoVices hope)
    (unqualifiedPremise : ∀ v, theological v → ¬ betweenTwoVices v) :
    ¬ theological hope := fun h => unqualifiedPremise hope h twoExcesses

/-- II-II.17.5, arg. 3. The objection takes the expectation characteristic of long-suffering as sufficient for assigning any such act to a moral virtue. -/
theorem sharing_the_description_expectation_with_longsuffering_does_not_classify_hope_without_a_uniqueness_rule
    {V : Type}
    (involvesExpectation belongsToLongsuffering moral : V → Prop)
    (hope : V)
    (expectation : involvesExpectation hope)
    (restriction : ∀ v, involvesExpectation v → belongsToLongsuffering v)
    (fortitude : ∀ v, belongsToLongsuffering v → moral v) :
    moral hope := fortitude hope (restriction hope expectation)

/-- II-II.17.5, arg. 4. That the magnanimous seek arduous things does not by itself prove that every pursuit of an arduous good is magnanimity. -/
theorem the_appeal_to_magnanimity_transfers_an_attribution_by_way_of_arduousness
    {A : Type}
    (arduousAim magnanimousAct : A → Prop)
    (actOfHope : A)
    (hopefulAim : arduousAim actOfHope)
    (converse : ∀ a, arduousAim a → magnanimousAct a) :
    magnanimousAct actOfHope := converse actOfHope hopefulAim

/-- II-II.17.5, s. c.. First Corinthians 13 counts hope with faith and charity. The argument relies on how the group is understood. -/
theorem the_pauline_enumeration_supports_classification_given_its_common_theological_kind
    {V : Type}
    (includedInTriad theological : V → Prop)
    (hope : V)
    (paul : includedInTriad hope)
    (commonKind : ∀ v, includedInTriad v → theological v) :
    theological hope := commonKind hope paul

/-- II-II.17.5, ad 1. The reply places other things expected from God under God as ultimate end and first efficient cause. -/
theorem secondary_goods_can_be_referred_to_the_same_divine_end_and_source_of_aid
    {G : Type}
    (expected : G → Prop)
    (orderedTo obtainedThrough : G → G → Prop)
    (god good : G)
    (expectation : expected good)
    (finalCause : ∀ g, expected g → orderedTo g god)
    (efficientCause : ∀ g, expected g → obtainedThrough g god) :
    ∃ x, orderedTo good x ∧ obtainedThrough good x := ⟨god, finalCause good expectation, efficientCause good expectation⟩

/-- II-II.17.5, ad 2. Aquinas locates presumption in expecting a disproportionate good and distinguishes this from relying too much on divine help as such. -/
theorem the_measure_of_a_requested_good_can_fail_while_reliance_on_the_first_rule_remains_apt
    {A : Type}
    (reliesOnGod expectsDisproportionateGood warrantedExpectation : A → Prop)
    (episode : A)
    (reliance : reliesOnGod episode)
    (requestTooGreat : expectsDisproportionateGood episode)
    (proportion : ∀ a, expectsDisproportionateGood a → ¬ warrantedExpectation a) :
    ¬ (∀ a, reliesOnGod a → warrantedExpectation a) := fun h => proportion episode requestTooGreat (h episode reliance)

/-- II-II.17.5, ad 3. Expectation in the definition of theological hope concerns reliance on divine assistance, whereas long-suffering concerns delay. -/
theorem reliance_on_a_helpers_action_does_not_require_a_long_delay
    {A : Type}
    (reliesOnAid lengthilyDelayed awaitsThroughHope : A → Prop)
    (episode : A)
    (assistance : reliesOnAid episode)
    (speedy : ¬ lengthilyDelayed episode)
    (hopefulExpectation : ∀ a, reliesOnAid a → awaitsThroughHope a) :
    ¬ (∀ a, awaitsThroughHope a → lengthilyDelayed a) := fun h => speedy (h episode (hopefulExpectation episode assistance))

/-- II-II.17.5, ad 4. The reply distinguishes the great deeds that lie within magnanimity’s sphere from the arduous object reached by reliance on another. -/
theorem an_arduous_good_attainable_with_help_may_exceed_what_the_agent_can_do_unaided
    {G : Type}
    (arduous attainableWithAid withinOwnPower : G → Prop)
    (good : G)
    (difficult : arduous good)
    (assistance : attainableWithAid good)
    (beyondOwnPower : ¬ withinOwnPower good) :
    ¬ (∀ g, arduous g → attainableWithAid g → withinOwnPower g) := fun h => beyondOwnPower (h good difficult assistance)

/-- II-II.17.6, arg. 1. The objection interprets specification by object as uniqueness under the material object alone. -/
theorem the_objection_identifying_the_virtues_from_one_object_supposes_that_the_object_determines_the_habit_uniquely
    {V G : Type}
    (objectOf : V → G)
    (hope faith : V)
    (commonGod : objectOf hope = objectOf faith)
    (materialUniqueness : ∀ x y, objectOf x = objectOf y → x = y) :
    hope = faith := materialUniqueness hope faith commonGod

/-- II-II.17.6, arg. 2. The Creed professes expectation of resurrection and the life to come. The objection takes inclusion in a profession of faith as assignment of a proper act. -/
theorem mention_of_expectation_in_the_creed_requires_an_extra_step_to_make_expectation_a_proper_act_of_faith
    {A : Type}
    (namedInCreed properToFaith properToHope : A → Prop)
    (expectation : A)
    (creed : namedInCreed expectation)
    (attribution : ∀ a, namedInCreed a → properToFaith a)
    (expectationOfLife : properToHope expectation) :
    ∃ a, properToHope a ∧ properToFaith a := ⟨expectation, expectationOfLife, attribution expectation creed⟩

/-- II-II.17.6, arg. 3. Tending toward God is common to both in the objection. Identity follows only if that one description determines a single virtue. -/
theorem the_identification_of_hope_with_charity_requires_uniqueness_for_every_movement_toward_god
    {V : Type}
    (tendsToGod : V → Prop)
    (hope charity : V)
    (hopeful : tendsToGod hope)
    (restriction : ∀ v, tendsToGod v → v = charity) :
    hope = charity := restriction hope hopeful

/-- II-II.17.6, s. c.. Aquinas appeals to Gregory’s count of the virtues. Taking counting to individuate the entries precludes the identification. -/
theorem counting_three_distinct_virtues_excludes_collapsing_the_entries_for_faith_and_hope
    {V N : Type}
    (placeInCount : V → N)
    (hope faith : V)
    (hopePlace faithPlace : N)
    (hopeEntry : placeInCount hope = hopePlace)
    (faithEntry : placeInCount faith = faithPlace)
    (separatePositions : hopePlace ≠ faithPlace) :
    hope ≠ faith := fun h => separatePositions (hopeEntry.symm.trans ((congrArg placeInCount h).trans faithEntry))

/-- II-II.17.6, ad 1. Aquinas invokes the previously established role of an object’s formal description in distinguishing habits. -/
theorem a_distinction_of_formal_aspects_suffices_for_distinct_habits_with_one_divine_object
    {V G M : Type}
    (objectOf : V → G)
    (mode : V → M)
    (faith hope : V)
    (godAsObject : objectOf faith = objectOf hope)
    (truthAndHelp : mode faith ≠ mode hope) :
    objectOf faith = objectOf hope ∧ faith ≠ hope := Aquinas.HopeAndItsObject.a_common_divine_object_allows_distinct_modes_of_adherence objectOf mode faith hope godAsObject truthAndHelp

/-- II-II.17.6, ad 2. The reply explains the Creed’s expectation through the faith that hope already presupposes. -/
theorem the_expression_of_hope_can_manifest_a_prior_belief_in_a_promised_good
    {P : Type}
    (hopes apprehendsPossibility believesPromise : P → Prop)
    (speaker : P)
    (confessedHope : hopes speaker)
    (appetite : ∀ p, hopes p → apprehendsPossibility p)
    (revealedPromise : ∀ p, apprehendsPossibility p → believesPromise p) :
    believesPromise speaker := Aquinas.HopeAndItsObject.hope_for_an_unseen_end_presupposes_belief_in_its_possibility hopes apprehendsPossibility believesPromise speaker confessedHope appetite revealedPromise

/-- II-II.17.6, ad 3. Aquinas distinguishes an end to be obtained with aid from love uniting the person’s affection to God. -/
theorem a_distinction_between_reliance_for_an_end_and_union_of_affection_distinguishes_hope_from_charity
    {V M : Type}
    (mode : V → M)
    (hope charity : V)
    (reliesForEnd unionOfAffection : M)
    (hopefulMode : mode hope = reliesForEnd)
    (charitableMode : mode charity = unionOfAffection)
    (formalDistinction : reliesForEnd ≠ unionOfAffection) :
    hope ≠ charity := fun h => formalDistinction (hopefulMode.symm.trans ((congrArg mode h).trans charitableMode))

/-- II-II.17.7, arg. 1. The objection interprets hope as an entry into faith and takes the order of entry to be the order of acquiring the habits. -/
theorem the_psalm_gloss_entails_prior_hope_if_entry_means_a_prerequisite_for_the_habit_of_faith
    {V : Type}
    (entryInto precedes : V → V → Prop)
    (hope faith : V)
    (gloss : entryInto hope faith)
    (orderOfEntry : ∀ x y, entryInto x y → precedes x y) :
    precedes hope faith := orderOfEntry hope faith gloss

/-- II-II.17.7, arg. 2. The objection takes the mention of things hoped for in the definition of faith to establish prior possession of hope. -/
theorem the_appeal_to_the_definition_in_hebrews_requires_the_priority_of_every_term_mentioned
    {V : Type}
    (mentionedInDefinition priorTo : V → V → Prop)
    (hope faith : V)
    (hebrews : mentionedInDefinition hope faith)
    (proposedPriority : ∀ x y, mentionedInDefinition x y → priorTo x y) :
    priorTo hope faith := proposedPriority hope faith hebrews

/-- II-II.17.7, arg. 3. The image of ploughing in hope in First Corinthians 9 is extended to a priority of hope for every meritorious act, then applied to an act of faith. -/
theorem the_inference_from_pauls_ploughman_to_every_meritorious_act_uses_a_generalization
    {A : Type}
    (meritorious hasPriorHope : A → Prop)
    (actOfFaith : A)
    (merit : meritorious actOfFaith)
    (generalization : ∀ a, meritorious a → hasPriorHope a) :
    hasPriorHope actOfFaith := generalization actOfFaith merit

/-- II-II.17.7, s. c.. Matthew 1 records Abraham begetting Isaac. The priority of faith rests on the gloss connecting the persons and the virtues. -/
theorem the_allegorical_reading_of_abraham_and_isaac_transfers_the_order_of_generation_to_faith_and_hope
    {P V : Type}
    (signifies : P → V)
    (begets : P → P → Prop)
    (givesRiseTo : V → V → Prop)
    (abraham isaac : P)
    (faith hope : V)
    (genealogy : begets abraham isaac)
    (firstSign : signifies abraham = faith)
    (secondSign : signifies isaac = hope)
    (gloss : ∀ p q, begets p q → givesRiseTo (signifies p) (signifies q)) :
    givesRiseTo faith hope := firstSign ▸ secondSign ▸ gloss abraham isaac genealogy

/-- II-II.17.7, ad 1. Aquinas reads the gloss as referring either to the thing believed, later seen, or to the strengthening of an already possessed faith. -/
theorem entry_into_the_vision_of_a_believed_good_is_distinct_from_prior_acquisition_of_belief
    {P : Type}
    (alreadyBelieves strengthenedByHope beginsBeliefOnlyAfterHope : P → Prop)
    (pilgrim : P)
    (existingBelief : alreadyBelieves pilgrim)
    (strengthening : strengthenedByHope pilgrim)
    (chronology : ∀ p, alreadyBelieves p → ¬ beginsBeliefOnlyAfterHope p) :
    ∃ p, strengthenedByHope p ∧ ¬ beginsBeliefOnlyAfterHope p := ⟨pilgrim, strengthening, chronology pilgrim existingBelief⟩

/-- II-II.17.7, ad 2. The reply takes the circumlocution in Hebrews to identify an object through what follows faith. Being named for this purpose does not put the consequence earlier in origin. -/
theorem a_later_consequence_can_designate_an_unseen_object_in_an_explanation
    {V : Type}
    (designatesInAccount follows : V → V → Prop)
    (hope faith : V)
    (description : designatesInAccount hope faith)
    (order : follows hope faith)
    (asymmetry : ∀ x y, follows x y → ¬ follows y x) :
    ¬ (∀ x y, designatesInAccount x y → follows y x) := fun h => asymmetry hope faith order (h hope faith description)

/-- II-II.17.7, ad 3. Aquinas allows concomitant or subsequent hope and denies the need for hope temporally prior to every meritorious act. -/
theorem a_concomitant_hope_supplies_an_alternative_to_a_preceding_hope
    {A : Type}
    (meritorious hasConcomitantHope hasPrecedingHope : A → Prop)
    (firstAct : A)
    (merit : meritorious firstAct)
    (accompanies : hasConcomitantHope firstAct)
    (noEarlierHope : ¬ hasPrecedingHope firstAct) :
    hasConcomitantHope firstAct ∧ ¬ (∀ a, meritorious a → hasPrecedingHope a) := ⟨accompanies, fun h => noEarlierHope (h firstAct merit)⟩

/-- II-II.17.8, arg. 1. The objection cites Ambrose’s order from faith to charity and from charity to hope. -/
theorem reading_ambroses_sequence_as_a_single_transitive_order_places_faith_before_hope_through_charity
    {V : Type}
    (precedes : V → V → Prop)
    (faith charity hope : V)
    (firstStep : precedes faith charity)
    (secondStep : precedes charity hope)
    (transitivity : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes faith hope ∧ precedes charity hope := ⟨transitivity faith charity hope firstStep secondStep, secondStep⟩

/-- II-II.17.8, arg. 2. The objection cites City of God XIV about good movements of affection and applies its attribution to hope. -/
theorem extending_augustines_origin_of_good_affects_to_every_act_of_hope_places_it_under_charity
    {A : Type}
    (actOfHope goodAffect arisesFromCharity : A → Prop)
    (hopefulGood : ∀ a, actOfHope a → goodAffect a)
    (readingOfAugustine : ∀ a, goodAffect a → arisesFromCharity a) :
    ∀ a, actOfHope a → arisesFromCharity a := fun a h => readingOfAugustine a (hopefulGood a h)

/-- II-II.17.8, arg. 3. The objection extends Lombard’s account of prior merit to hope without qualification and puts the charity informing merit first. -/
theorem lombards_order_of_merit_places_charity_before_hope_if_applied_to_an_unqualified_hope
    {V : Type}
    (priorTo : V → V → Prop)
    (charity merit hope : V)
    (informsMerit : priorTo charity merit)
    (interpretation : priorTo merit hope)
    (transitivity : ∀ x y z, priorTo x y → priorTo y z → priorTo x z) :
    priorTo charity hope := transitivity charity merit hope informsMerit interpretation

/-- II-II.17.8, s. c.. First Timothy 1 speaks of charity from a good conscience. The gloss supplies the identification of the relevant good conscience with hope. -/
theorem the_gloss_on_a_good_conscience_yields_hope_as_disposing_toward_charity
    {V : Type}
    (disposesTo : V → V → Prop)
    (goodConscience hope charity : V)
    (apostolicOrder : disposesTo goodConscience charity)
    (gloss : goodConscience = hope) :
    disposesTo hope charity := gloss ▸ apostolicOrder

/-- II-II.17.8, ad 1. The brief reply points to the respondeo’s distinction of two orders in which hope and charity can be prior. -/
theorem the_answer_to_ambrose_distinguishes_order_of_generation_from_perfection_by_charity
    {V : Type}
    (disposesTo perfects : V → V → Prop)
    (hope charity : V)
    (generation : disposesTo hope charity)
    (perfection : perfects charity hope)
    (ordering : ∀ v, ¬ disposesTo v v) :
    hope ≠ charity ∧ perfects charity hope := Aquinas.HopeAndItsObject.order_of_origin_and_order_of_perfection_can_run_in_reverse disposesTo perfects hope charity generation perfection ordering

/-- II-II.17.8, ad 2. Every appetite for a hoped-for good presupposes some love of that good. Aquinas assigns expectation from God as a friend specifically to formed hope. -/
theorem loving_the_good_expected_need_not_amount_to_the_love_of_a_friend
    {A : Type}
    (hopesForGood lovesExpectedGood asksAsFriend formed : A → Prop)
    (episode : A)
    (hope : hopesForGood episode)
    (loveOfObject : ∀ a, hopesForGood a → lovesExpectedGood a)
    (notYetFormed : ¬ formed episode)
    (friendship : ∀ a, asksAsFriend a → formed a) :
    lovesExpectedGood episode ∧ ¬ asksAsFriend episode := ⟨loveOfObject episode hope, fun h => notYetFormed (friendship episode h)⟩

/-- II-II.17.8, ad 3. The reply restricts the relevant hope to an act informed by charity. The restriction matters when another kind of expectation is present. -/
theorem lombards_priority_can_hold_for_formed_hope_without_becoming_a_priority_for_every_hope
    {A : Type}
    (hope formed hasPriorCharity : A → Prop)
    (early : A)
    (earlyHope : hope early)
    (noCharityYet : ¬ hasPriorCharity early)
    (formation : ∀ a, formed a → hasPriorCharity a) :
    ¬ formed early ∧ ¬ (∀ a, hope a → hasPriorCharity a) := ⟨fun h => noCharityYet (formation early h), fun h => noCharityYet (h early earlyHope)⟩

end Aquinas.PriorityAndMeasureOfHopeDisputed
