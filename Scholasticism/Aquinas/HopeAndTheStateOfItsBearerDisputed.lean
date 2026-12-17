import Scholasticism.Aquinas.PriorityAndMeasureOfHopeDisputed
import Scholasticism.Aquinas.HopeInItsSubjects

namespace Aquinas.HopeAndTheStateOfItsBearerDisputed

/-- II-II.18.1, arg. 1. The objection applies to every arduous good the account of the irascible appetite proper to sensible goods. -/
theorem assigning_every_arduous_object_to_the_irascible_appetite_would_confine_hope_to_that_power
    {G : Type}
    (arduous properToIrascible objectOfHope : G → Prop)
    (hope : ∀ g, objectOfHope g → arduous g)
    (broadAssignment : ∀ g, arduous g → properToIrascible g) :
    ∀ g, objectOfHope g → properToIrascible g := fun g h => broadAssignment g (hope g h)

/-- II-II.18.1, arg. 2. The objection takes the perfection of the will by charity as removing the need for any further virtue in it. -/
theorem the_sufficiency_objection_would_exclude_a_second_virtue_only_if_charity_perfected_every_act_in_the_same_respect
    {A : Type}
    (actOfWill perfectedByCharity requiresFurtherHabit : A → Prop)
    (allActs : ∀ a, actOfWill a → perfectedByCharity a)
    (sufficiency : ∀ a, perfectedByCharity a → ¬ requiresFurtherHabit a) :
    ∀ a, actOfWill a → ¬ requiresFurtherHabit a := fun a h => sufficiency a (allActs a h)

/-- II-II.18.1, arg. 3. The objection observes the coexistence of acts of hope and charity but assumes that two distinct simultaneous acts cannot belong to one power. -/
theorem a_universal_incompatibility_of_simultaneous_acts_would_exclude_a_common_power_for_hope_and_love
    {A P : Type}
    (powerOf : A → P)
    (simultaneous : A → A → Prop)
    (hope charity : A)
    (together : simultaneous hope charity)
    (distinctActs : hope ≠ charity)
    (exclusion : ∀ x y, simultaneous x y → x ≠ y → powerOf x ≠ powerOf y) :
    powerOf hope ≠ powerOf charity := exclusion hope charity together distinctActs

/-- II-II.18.1, s. c.. The argument cites De Trinitate for memory, understanding and will, then excludes the two cognitive powers as subjects of hope. -/
theorem eliminating_the_two_cognitive_powers_from_augustines_threefold_division_leaves_the_will
    {P : Type}
    (subjectOfHope memory intellect will : P)
    (division : subjectOfHope = memory ∨ subjectOfHope = intellect ∨ subjectOfHope = will)
    (notMemory : subjectOfHope ≠ memory)
    (notIntellect : subjectOfHope ≠ intellect) :
    subjectOfHope = will := division.elim (fun h => False.elim (notMemory h)) (fun h => h.elim (fun e => False.elim (notIntellect e)) id)

/-- II-II.18.1, ad 1. Aquinas restricts arduity in the sensitive appetite to the sensible. The divine good exceeds its range. -/
theorem the_sensible_range_of_the_irascible_appetite_excludes_the_divine_good
    {P G : Type}
    (reaches : P → G → Prop)
    (sensible : G → Prop)
    (senseAppetite : P)
    (divineGood : G)
    (rangeOfAppetite : ∀ g, reaches senseAppetite g → sensible g)
    (divineObject : ¬ sensible divineGood) :
    ¬ reaches senseAppetite divineGood := Aquinas.HopeInItsSubjects.divine_good_exceeds_the_scope_of_sense_appetite reaches sensible senseAppetite divineGood rangeOfAppetite divineObject

/-- II-II.18.1, ad 2. Charity perfects loving and hope perfects hoping. Belonging to the same will does not identify the perfections specified by those acts. -/
theorem one_power_can_be_perfected_in_two_different_acts
    {A P : Type}
    (powerOf : A → P)
    (loving hoping : A)
    (will : P)
    (loveSubject : powerOf loving = will)
    (hopeSubject : powerOf hoping = will)
    (acts : loving ≠ hoping) :
    ¬ (∀ x y, powerOf x = powerOf y → x = y) := fun h => acts (h loving hoping (loveSubject.trans hopeSubject.symm))

/-- II-II.18.1, ad 3. The reply compares ordered acts of intellect with ordered acts of hope and charity in the will. -/
theorem ordered_simultaneous_acts_provide_an_exception_to_the_unqualified_exclusion
    {A P : Type}
    (powerOf : A → P)
    (orderedTogether : A → A → Prop)
    (first second : A)
    (integration : orderedTogether first second)
    (commonPower : powerOf first = powerOf second)
    (distinct : first ≠ second) :
    ¬ (∀ x y, orderedTogether x y → powerOf x = powerOf y → x = y) := fun h => distinct (h first second integration commonPower)

/-- II-II.18.2, arg. 1. The objector joins Christ’s possession of beatitude from conception to the gloss that gives him the Psalmist’s words of hope. -/
theorem the_christological_reading_of_the_psalm_supplies_a_blessed_subject_of_some_expectation
    {P : Type}
    (enjoysBeatitude hasSomeExpectation : P → Prop)
    (christ : P)
    (christology : enjoysBeatitude christ)
    (gloss : hasSomeExpectation christ) :
    ¬ (∀ p, enjoysBeatitude p → ¬ hasSomeExpectation p) := fun h => h christ christology gloss

/-- II-II.18.2, arg. 2. The objector compares attainment with continuation, treating continued beatitude as a future, arduous and attainable good. All four conditions of the earlier definition are then present. -/
theorem the_continuation_objection_depends_on_its_being_a_new_future_good
    {G : Type} (account : Aquinas.HopeAndItsObject.Prospect G) (continuation : G)
    (good : account.good continuation) (temporalReading : account.future continuation)
    (difficult : account.arduous continuation) (attainable : account.possible continuation) :
    Aquinas.HopeAndItsObject.HopeObject account continuation :=
  ⟨good, temporalReading, difficult, attainable⟩

/-- II-II.18.2, arg. 3. Prayer for others supplies an expected good for its beneficiaries, leaving open the habit from which that prayer arises. -/
theorem the_intercession_objection_infers_expectation_for_others_from_the_prayer_of_the_blessed
    {P : Type}
    (blessed : P → Prop)
    (intercedesFor expectsGoodFor : P → P → Prop)
    (saint beneficiary : P)
    (beatitude : blessed saint)
    (prayer : intercedesFor saint beneficiary)
    (interpretation : ∀ p q, intercedesFor p q → expectsGoodFor p q) :
    ∃ p, blessed p ∧ expectsGoodFor p beneficiary := ⟨saint, beatitude, interpretation saint beneficiary prayer⟩

/-- II-II.18.2, arg. 4. The objection invokes Revelation 6 and Augustine to distinguish present spiritual glory from an expectation concerning the body. -/
theorem the_pending_glory_of_the_body_provides_a_distinct_future_good_in_the_objection
    {P G : Type}
    (possesses awaits : P → G → Prop)
    (saint : P)
    (vision bodilyGlory : G)
    (presentVision : possesses saint vision)
    (pending : awaits saint bodilyGlory)
    (distinction : vision ≠ bodilyGlory) :
    ∃ g h, possesses saint g ∧ awaits saint h ∧ g ≠ h := ⟨vision, bodilyGlory, presentVision, pending, distinction⟩

/-- II-II.18.2, s. c.. Romans 8 contrasts seeing with hoping. On the reading that the blessed already enjoy the vision, a necessary feature of the hoped-for object fails. -/
theorem the_present_vision_in_romans_rules_out_hope_for_that_very_good
    {G : Type} (account : Aquinas.HopeAndItsObject.Prospect G) (vision : G)
    (enjoyed : G → Prop) (beatitude : enjoyed vision)
    (alreadyPresent : ∀ g, enjoyed g → ¬ account.future g) :
    ¬ Aquinas.HopeAndItsObject.HopeObject account vision :=
  Aquinas.HopeInItsSubjects.present_possession_excludes_hope_under_the_same_description
    account vision enjoyed beatitude alreadyPresent

/-- II-II.18.2, ad 1. Aquinas distinguishes Christ as comprehensor with respect to divine fruition from Christ as viator with respect to the passibility of his human nature. -/
theorem the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good
    {G : Type}
    (possessed expected : G → Prop)
    (vision impassibility : G)
    (divineFruition : possessed vision)
    (bodilyExpectation : expected impassibility)
    (futureCondition : ∀ g, expected g → ¬ possessed g) :
    vision ≠ impassibility := fun h => futureCondition impassibility bodilyExpectation (h ▸ divineFruition)

/-- II-II.18.2, ad 2. The reply describes eternal fruition as beyond the succession of present, past and future. Its continuation lacks the relevant feature of a hoped-for object. -/
theorem participation_in_eternity_removes_the_futurity_needed_for_hope_of_continuation
    {G : Type} (account : Aquinas.HopeAndItsObject.Prospect G) (continuation : G)
    (eternallyEnjoyed : G → Prop) (participation : eternallyEnjoyed continuation)
    (beyondSuccession : ∀ g, eternallyEnjoyed g → ¬ account.future g) :
    ¬ Aquinas.HopeAndItsObject.HopeObject account continuation :=
  Aquinas.HopeInItsSubjects.present_possession_excludes_hope_under_the_same_description
    account continuation eternallyEnjoyed participation beyondSuccession

/-- II-II.18.2, ad 3. The reply distinguishes an exteriorly similar act arising from charity after its agent already enjoys the good once hoped for. -/
theorem charitable_expectation_for_others_can_persist_after_personal_fruition
    {P : Type}
    (hasPersonalHope enjoysBeatitude : P → Prop)
    (lovinglyDesiresFor : P → P → Prop)
    (saint friend : P)
    (enjoyment : enjoysBeatitude saint)
    (endOfHope : ∀ p, enjoysBeatitude p → ¬ hasPersonalHope p)
    (charity : lovinglyDesiresFor saint friend) :
    ¬ (∀ p q, lovinglyDesiresFor p q → hasPersonalHope p) := fun h => endOfHope saint enjoyment (h saint friend charity)

/-- II-II.18.2, ad 4. Aquinas’s answer compares two conditions of the agent. The one enjoying glory already has the sufficient cause of bodily glory. -/
theorem a_bodily_good_can_be_arduous_relative_to_nature_and_easily_attainable_given_the_souls_glory
    {S G : Type}
    (arduous hasSufficientCause : S → G → Prop)
    (nature glory : S)
    (bodilyGood : G)
    (byNature : arduous nature bodilyGood)
    (glorified : hasSufficientCause glory bodilyGood)
    (efficacy : ∀ s g, hasSufficientCause s g → ¬ arduous s g) :
    ∃ g, arduous nature g ∧ ¬ arduous glory g := ⟨bodilyGood, byNature, efficacy glory bodilyGood glorified⟩

/-- II-II.18.3, arg. 1. The objection takes Matthew 25 and the saying in Job 40 to concern the same subject and uses hope without distinguishing its object. -/
theorem the_two_biblical_attributions_would_exhibit_a_damned_subject_of_hope_under_the_same_sense
    {P : Type}
    (damned hasHopeInJob : P → Prop)
    (devil : P)
    (matthew : damned devil)
    (readingOfJob : hasHopeInJob devil) :
    ∃ p, damned p ∧ hasHopeInJob p := ⟨devil, matthew, readingOfJob⟩

/-- II-II.18.3, arg. 2. James 2 supplies belief with trembling. The further extension to unformed hope depends on a parity of their possible subjects. -/
theorem the_analogy_from_the_demons_faith_to_hope_requires_a_common_condition_for_both_unformed_habits
    {P : Type}
    (hasUnformedFaith hasUnformedHope : P → Prop)
    (demon : P)
    (james : hasUnformedFaith demon)
    (parity : ∀ p, hasUnformedFaith p → hasUnformedHope p) :
    hasUnformedHope demon := parity demon james

/-- II-II.18.3, arg. 3. The objection reasons from the unchanging tree of Ecclesiastes and an earlier hope to the continuance of that hope after death. -/
theorem unchanged_merit_preserves_hope_only_if_hope_is_determined_by_merit_alone
    {S M : Type}
    (merit : S → M)
    (hoping : S → Prop)
    (earlier later : S)
    (fixedRecord : merit earlier = merit later)
    (earthlyHope : hoping earlier)
    (dependsOnlyOnRecord : ∀ x y, merit x = merit y → hoping x → hoping y) :
    hoping later := dependsOnlyOnRecord earlier later fixedRecord earthlyHope

/-- II-II.18.3, s. c.. Romans 12 associates hope with joy. Isaiah 65 supplies the contrary description of distress as the article reads it. -/
theorem the_contrast_of_romans_and_isaiah_excludes_hope_given_the_absence_of_the_joy_it_would_bring
    {P : Type}
    (hasHope joyOfHope inDescribedState : P → Prop)
    (romans : ∀ p, hasHope p → joyOfHope p)
    (isaiahReading : ∀ p, inDescribedState p → ¬ joyOfHope p) :
    ∀ p, inDescribedState p → ¬ hasHope p := fun p h hope => isaiahReading p h (romans p hope)

/-- II-II.18.3, ad 1. Gregory’s reading can refer Job’s saying to the devil’s members. The alternative reply refers it to the devil’s expectation of victory over the saints. -/
theorem expectation_of_victory_over_another_has_a_different_object_from_hope_for_beatitude
    {A G : Type}
    (objectOf : A → G)
    (anticipatedVictory theologicalHope : A)
    (victory beatitude : G)
    (jobReading : objectOf anticipatedVictory = victory)
    (principalEnd : objectOf theologicalHope = beatitude)
    (distinctEnds : victory ≠ beatitude) :
    anticipatedVictory ≠ theologicalHope := fun h => distinctEnds (jobReading.symm.trans ((congrArg objectOf h).trans principalEnd))

/-- II-II.18.3, ad 2. Augustine distinguishes objects of faith and hope. A person can believe in the reality of a divine good while recognizing it as unattainable in the state being discussed. -/
theorem a_good_one_cannot_obtain_fails_the_possibility_condition_even_if_it_is_believed
    {G : Type} (account : Aquinas.HopeAndItsObject.Prospect G) (beatitude : G)
    (believed : G → Prop) (assent : believed beatitude)
    (impossible : ¬ account.possible beatitude) :
    believed beatitude ∧ ¬ Aquinas.HopeAndItsObject.HopeObject account beatitude :=
  ⟨assent, Aquinas.HopeInItsSubjects.an_apprehended_impossibility_excludes_the_act_of_hope
    account beatitude impossible⟩

/-- II-II.18.3, ad 3. Aquinas applies the same distinction to the cessation of hope in beatitude and its absence under an apprehended impossibility. -/
theorem a_change_of_state_can_change_hope_without_changing_the_record_of_merit
    {S M : Type}
    (merit : S → M)
    (hopes : S → Prop)
    (earthly later : S)
    (sameRecord : merit earthly = merit later)
    (changeOfState : hopes earthly ∧ ¬ hopes later) :
    ¬ (∀ x y, merit x = merit y → (hopes x ↔ hopes y)) := fun h => changeOfState.2 ((h earthly later sameRecord).1 changeOfState.1)

/-- II-II.18.4, arg. 1. The objection locates hope in will and certainty in intellect and treats these attributions as exclusive. -/
theorem an_exclusively_intellectual_account_of_certainty_would_rule_it_out_for_an_act_of_will
    {A : Type}
    (inWill inIntellect certain : A → Prop)
    (hope : A)
    (subjectOfHope : inWill hope)
    (distinction : ∀ a, inWill a → ¬ inIntellect a)
    (proposedRestriction : ∀ a, certain a → inIntellect a) :
    ¬ certain hope := fun h => distinction hope subjectOfHope (proposedRestriction hope h)

/-- II-II.18.4, arg. 2. The objection appeals to the earlier discussion of whether a person in this life knows with certainty that they have grace. -/
theorem uncertainty_about_present_grace_would_defeat_hope_if_certainty_had_to_depend_on_knowing_ones_merits
    {P : Type}
    (certainHope knowsOwnGrace : P → Prop)
    (pilgrim : P)
    (uncertainState : ¬ knowsOwnGrace pilgrim)
    (proposedGround : ∀ p, certainHope p → knowsOwnGrace p) :
    ¬ certainHope pilgrim := fun h => uncertainState (proposedGround pilgrim h)

/-- II-II.18.4, arg. 3. The objection tests certainty as indefectibility of the outcome against a case of hope followed by failure. -/
theorem failure_of_someone_who_hoped_refutes_a_guarantee_of_eventual_attainment_for_every_such_person
    {P : Type}
    (hoped attained : P → Prop)
    (pilgrim : P)
    (earthlyHope : hoped pilgrim)
    (failure : ¬ attained pilgrim) :
    ¬ (∀ p, hoped p → attained p) := fun h => failure (h pilgrim earthlyHope)

/-- II-II.18.4, s. c.. Second Timothy 1 expresses confidence in the power of the one believed. Lombard describes hope as a certain expectation of beatitude. -/
theorem pauls_confidence_in_the_guardian_of_his_deposit_gives_a_ground_for_certain_expectation
    {P : Type}
    (trustsGuardian certainOfPower expectsWithConfidence : P → Prop)
    (apostle : P)
    (belief : trustsGuardian apostle)
    (testimony : certainOfPower apostle)
    (reading : ∀ p, trustsGuardian p → certainOfPower p → expectsWithConfidence p) :
    expectsWithConfidence apostle := reading apostle belief testimony

/-- II-II.18.4, ad 1. The brief reply refers back to the account of participation in the certainty of faith, which guides the act of hope. -/
theorem the_reply_places_certainty_in_the_appetite_by_the_direction_it_receives
    {A G : Type}
    (guidedBy : A → G → Prop)
    (certainGuide : G → Prop)
    (certainTendency : A → Prop)
    (hope : A)
    (faith : G)
    (direction : guidedBy hope faith)
    (guide : certainGuide faith)
    (participation : ∀ a g, guidedBy a g → certainGuide g → certainTendency a) :
    certainTendency hope := Aquinas.HopeInItsSubjects.hope_can_participate_in_the_certainty_of_its_guide guidedBy certainGuide certainTendency hope faith direction guide participation

/-- II-II.18.4, ad 2. Aquinas includes the case of the person who can still receive grace and takes divine omnipotence and mercy as the principal ground. -/
theorem confidence_in_the_power_and_mercy_of_god_is_distinct_from_certainty_about_ones_present_state
    {P : Type}
    (knowsOwnGrace believesDivineAid hasGroundForHope : P → Prop)
    (pilgrim : P)
    (uncertainty : ¬ knowsOwnGrace pilgrim)
    (faith : believesDivineAid pilgrim)
    (ground : ∀ p, believesDivineAid p → hasGroundForHope p) :
    ¬ (∀ p, hasGroundForHope p → knowsOwnGrace p) := fun h => uncertainty (h pilgrim (ground pilgrim faith))

/-- II-II.18.4, ad 3. The reply attributes failure to an obstacle of free choice and distinguishes it from insufficiency of divine power or mercy. -/
theorem an_obstruction_by_the_recipient_is_compatible_with_the_sufficiency_of_the_aid
    {P : Type}
    (withdrawsFromAid attains aidSufficient : P → Prop)
    (pilgrim : P)
    (obstacle : withdrawsFromAid pilgrim)
    (obstruction : ∀ p, withdrawsFromAid p → ¬ attains p)
    (sufficientHelp : aidSufficient pilgrim) :
    ¬ (∀ p, aidSufficient p → attains p) := fun h => obstruction pilgrim obstacle (h pilgrim sufficientHelp)

end Aquinas.HopeAndTheStateOfItsBearerDisputed
