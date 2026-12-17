import Scholasticism.Aquinas.FaithAsHabitDisputed

namespace Aquinas.UnityAndCertaintyDisputed

/-- II-II.4.5, arg. 1. The objection contrasts the true as the object of faith with the good to which a virtue orders its bearer. -/
theorem separating_truth_from_every_good_would_exclude_a_truth_directed_habit_from_virtue
    {H : Type}
    (virtue directedToGood directedToTruth : H → Prop)
    (faith : H)
    (truth : directedToTruth faith)
    (proposedSeparation : ∀ h, directedToTruth h → ¬ directedToGood h)
    (goodOfVirtue : ∀ h, virtue h → directedToGood h) :
    ¬ virtue faith := fun h => proposedSeparation faith truth (goodOfVirtue faith h)

/-- II-II.4.5, arg. 2. The objection takes the imperfection of fallible belief to exclude it from acquired virtue and argues a fortiori against the higher infused rank. -/
theorem a_common_threshold_for_acquired_and_infused_virtue_would_extend_the_aristotelian_exclusion
    {H : Type}
    (reachesAcquiredStandard infusedVirtue : H → Prop)
    (faith : H)
    (aristotelianExclusion : ¬ reachesAcquiredStandard faith)
    (proposedThreshold : ∀ h, infusedVirtue h → reachesAcquiredStandard h) :
    ¬ infusedVirtue faith := fun h => aristotelianExclusion (proposedThreshold faith h)

/-- II-II.4.5, arg. 3. The objection uses identity of species and the absence of the connection of virtues in unformed faith. -/
theorem treating_virtue_as_invariant_under_species_alone_would_transfer_the_failure_of_unformed_faith
    {H K : Type}
    (species : H → K)
    (virtue : H → Prop)
    (formed unformed : H)
    (sameKind : species formed = species unformed)
    (disconnected : ¬ virtue unformed)
    (invariant : ∀ h k, species h = species k → virtue h → virtue k) :
    ¬ virtue formed := fun h => disconnected (invariant formed unformed sameKind h)

/-- II-II.4.5, arg. 4. The objection treats the lists of charisms and fruits in First Corinthians and Galatians as exclusive classifications. -/
theorem reading_pauls_lists_as_disjoint_classes_would_exclude_faith_from_virtue
    {H : Type}
    (listedCharism listedFruit virtue : H → Prop)
    (faith : H)
    (paulineLists : listedCharism faith ∧ listedFruit faith)
    (exclusiveClasses : ∀ h, listedCharism h → ¬ virtue h) :
    listedFruit faith ∧ ¬ virtue faith := ⟨paulineLists.2, exclusiveClasses faith paulineLists.1⟩

/-- II-II.4.5, s. c.. Aquinas takes Romans 5 to name faith in justification and invokes the maxim that persons are justified through virtue. -/
theorem justification_by_faith_supports_its_classification_given_the_link_between_justification_and_virtue
    {H : Type}
    (justifies virtue : H → Prop)
    (faith : H)
    (romans : justifies faith)
    (principle : ∀ h, justifies h → virtue h) :
    ∃ h, justifies h ∧ virtue h := ⟨faith, romans, principle faith romans⟩

/-- II-II.4.5, ad 1. Aquinas treats truth as the intellect’s good, and adds charity’s ordering of the will for formed faith. -/
theorem the_true_is_a_good_for_the_intellect_that_it_perfects
    {H : Type}
    (ordersToTruth perfectsIntellect ordersToAGood : H → Prop)
    (faith : H)
    (truth : ordersToTruth faith)
    (intellectualPerfection : ∀ h, ordersToTruth h → perfectsIntellect h)
    (goodness : ∀ h, perfectsIntellect h → ordersToAGood h) :
    ordersToAGood faith := goodness faith (intellectualPerfection faith truth)

/-- II-II.4.5, ad 2. The reply appeals to the already established exclusion of falsehood from belief formally grounded in the First Truth. -/
theorem divine_veracity_distinguishes_faith_from_fallible_human_conjecture
    {C G : Type}
    (believed trueOf : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p) :
    ∀ p, ¬ trueOf p → ¬ believed p := Aquinas.ObjectOfFaith.faith_excludes_false believed trueOf ground firstTruth authority veracity

/-- II-II.4.5, ad 3. Aquinas distinguishes possession of a habit’s species from the perfection of the same habit in a rightly ordered act. -/
theorem members_of_one_species_can_differ_in_the_perfection_required_for_virtue
    {H K : Type}
    (species : H → K)
    (perfected : H → Prop)
    (formed unformed : H)
    (sameKind : species formed = species unformed)
    (completion : perfected formed)
    (defect : ¬ perfected unformed) :
    ¬ (∀ h k, species h = species k → perfected h → perfected k) := fun h => defect (h formed unformed sameKind completion)

/-- II-II.4.5, ad 4. Aquinas rejects identifying the faith enumerated among particular charisms simply with the common gratuitous habit of faith. -/
theorem a_particular_charism_cannot_be_identified_with_a_gift_common_to_all_believers
    {P : Type}
    (believer commonGift particularCharism : P → Prop)
    (member : P)
    (belongs : believer member)
    (distribution : ∀ p, believer p → commonGift p)
    (divisionOfGifts : ¬ particularCharism member) :
    ¬ (∀ p, commonGift p ↔ particularCharism p) := fun h => divisionOfGifts ((h member).1 (distribution member belongs))

/-- II-II.4.6, arg. 1. The objection reasons by the distinction between wisdom about eternal things and knowledge about temporal things. -/
theorem dividing_habits_by_the_time_of_their_material_objects_would_split_faith
    {H : Type}
    (treatsTemporal treatsEternal splitByObjects : H → Prop)
    (faith : H)
    (temporal : treatsTemporal faith)
    (eternal : treatsEternal faith)
    (proposedDivision : ∀ h, treatsTemporal h → treatsEternal h → splitByObjects h) :
    splitByObjects faith := proposedDivision faith temporal eternal

/-- II-II.4.6, arg. 2. The objection compares Isaiah’s future-tense confession to a later past-tense confession of the event. -/
theorem requiring_identical_tense_for_one_confession_would_separate_prophecy_and_subsequent_belief
    {C T : Type}
    (tense : C → T)
    (sameConfession : C → C → Prop)
    (early late : C)
    (distinctTenses : tense early ≠ tense late)
    (invariantForm : ∀ x y, sameConfession x y → tense x = tense y) :
    ¬ sameConfession early late := fun h => distinctTenses (invariantForm early late h)

/-- II-II.4.6, arg. 3. The objection identifies faith as an accident and distinguishes the subjects who possess it. -/
theorem one_numerical_accident_cannot_have_two_distinct_personal_subjects
    {H P : Type}
    (inheresIn : H → P → Prop)
    (first second : P)
    (distinctPersons : first ≠ second)
    (uniqueness : ∀ h p q, inheresIn h p → inheresIn h q → p = q) :
    ¬ (∃ h, inheresIn h first ∧ inheresIn h second) := by
  rintro ⟨h, hfirst, hsecond⟩
  exact distinctPersons (uniqueness h first second hfirst hsecond)

/-- II-II.4.6, s. c.. The appeal to Ephesians 4 supplies unity for faith in the common confession of one Lord. -/
theorem the_pauline_confession_of_one_faith_places_two_believers_under_one_shared_rule
    {P R : Type}
    (adheres : P → R → Prop)
    (believer : P → Prop)
    (commonFaith : R)
    (first second : P)
    (members : believer first ∧ believer second)
    (paulineUnity : ∀ p, believer p → adheres p commonFaith) :
    ∃ r, adheres first r ∧ adheres second r := ⟨commonFaith, paulineUnity first members.1, paulineUnity second members.2⟩

/-- II-II.4.6, ad 1. Aquinas relates temporal objects to the eternal First Truth, recalling the formal aspect of faith from the first question. -/
theorem a_temporal_topic_can_share_the_formal_ground_of_an_eternal_topic
    {C G : Type}
    (temporallyLocated believed : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (event divineClaim : C)
    (historical : temporallyLocated event)
    (articles : believed event ∧ believed divineClaim)
    (authority : ∀ c, believed c → ground c = firstTruth) :
    temporallyLocated event ∧ ground event = ground divineClaim := ⟨historical, (authority event articles.1).trans (authority divineClaim articles.2).symm⟩

/-- II-II.4.6, ad 2. Aquinas assigns pastness and futurity to the believer’s relation to one event. -/
theorem different_tenses_can_be_related_to_one_event_without_changing_its_identity
    {P E : Type}
    (expects recalls : P → E → Prop)
    (earlier later : P)
    (incarnation : E)
    (before : expects earlier incarnation)
    (after : recalls later incarnation) :
    ∃ e, expects earlier e ∧ recalls later e := ⟨incarnation, before, after⟩

/-- II-II.4.6, ad 3. The reply restricts the force of the third objection to numerical unity. -/
theorem numerical_difference_of_habits_does_not_require_a_difference_of_species
    {H K : Type}
    (species : H → K)
    (first second : H)
    (distinctPossessions : first ≠ second)
    (commonKind : species first = species second) :
    ∃ h k, h ≠ k ∧ species h = species k := ⟨first, second, distinctPossessions, commonKind⟩

/-- II-II.4.7, arg. 1. The objection reads the gloss on Luke 12 as calling fortitude a foundation and draws priority from that relation. -/
theorem the_foundation_image_in_the_gloss_gives_fortitude_priority_if_foundation_has_a_single_sense
    {V : Type}
    (foundationOf precedes : V → V → Prop)
    (fortitude faith : V)
    (gloss : foundationOf fortitude faith)
    (foundationRule : ∀ v w, foundationOf v w → precedes v w) :
    precedes fortitude faith := foundationRule fortitude faith gloss

/-- II-II.4.7, arg. 2. The objection reads the Psalm gloss as giving hope priority wherever it introduces someone to faith. -/
theorem reading_introduction_to_faith_as_absolutely_prior_would_put_hope_first
    {V : Type}
    (introducesTo priorTo : V → V → Prop)
    (hope faith : V)
    (gloss : introducesTo hope faith)
    (inference : ∀ v w, introducesTo v w → priorTo v w) :
    priorTo hope faith := inference hope faith gloss

/-- II-II.4.7, arg. 3. The objection construes the will’s obedient motion before belief as an act of the specific virtue of obedience. -/
theorem regarding_every_obedient_inclination_as_the_special_virtue_would_make_it_a_prerequisite_of_faith
    {A : Type}
    (believing presupposesObedientInclination presupposesSpecialVirtue : A → Prop)
    (assent : A)
    (faith : believing assent)
    (initialMotion : ∀ a, believing a → presupposesObedientInclination a)
    (identification : ∀ a, presupposesObedientInclination a → presupposesSpecialVirtue a) :
    presupposesSpecialVirtue assent := identification assent (initialMotion assent faith)

/-- II-II.4.7, arg. 4. The objection moves from charity’s giving faith the connection of a foundation to charity’s priority over faith. -/
theorem the_need_for_charity_in_a_connected_foundation_would_imply_priority_under_the_objections_rule
    {V : Type}
    (suppliesFoundation priorTo : V → V → Prop)
    (charity faith : V)
    (formed : suppliesFoundation charity faith)
    (transfer : ∀ v w, suppliesFoundation v w → priorTo v w) :
    priorTo charity faith := transfer charity faith formed

/-- II-II.4.7, arg. 5. The objection moves from the priority of a volition over intellectual assent to the order of the habits perfecting those acts. -/
theorem identifying_the_initiating_volition_with_an_act_of_charity_would_place_charity_before_faith
    {A H : Type}
    (precedes : A → A → Prop)
    (habitOf : A → H)
    (priorHabit : H → H → Prop)
    (volition assent : A)
    (efficientCause : precedes volition assent)
    (ordering : ∀ a b, precedes a b → priorHabit (habitOf a) (habitOf b)) :
    priorHabit (habitOf volition) (habitOf assent) := ordering volition assent efficientCause

/-- II-II.4.7, s. c.. Aquinas interprets substance in Hebrews 11 as a beginning and draws priority from that interpretation. -/
theorem the_substance_of_what_is_hoped_for_supplies_an_inchoative_priority
    {H : Type}
    (substanceOfHope beginningOfHope firstInThisOrder : H → Prop)
    (faith : H)
    (hebrews : substanceOfHope faith)
    (senseOfSubstance : ∀ h, substanceOfHope h → beginningOfHope h)
    (priority : ∀ h, beginningOfHope h → firstInThisOrder h) :
    firstInThisOrder faith := priority faith (senseOfSubstance faith hebrews)

/-- II-II.4.7, ad 1. The reply refers back to the main distinction between prior removal of an obstacle and priority as a principle of an act. -/
theorem removal_of_a_particular_obstacle_can_precede_faith_without_supplying_its_universal_principle
    {V : Type}
    (removesFear priorAsCondition givesObject : V → Prop)
    (courage : V)
    (fortitude : removesFear courage)
    (condition : ∀ v, removesFear v → priorAsCondition v)
    (formalObject : ¬ givesObject courage) :
    ∃ v, priorAsCondition v ∧ ¬ givesObject v := ⟨courage, condition courage fortitude, formalObject⟩

/-- II-II.4.7, ad 2. Aquinas distinguishes hope opening an initial route to faith from hope helping a believer adhere firmly. -/
theorem hope_for_beatitude_presupposes_belief_in_its_possibility_and_can_sustain_later_perseverance
    {P : Type}
    (hopesForBeatitude believesPossible hopesAsSupport canPersevere : P → Prop)
    (believer : P)
    (hope : hopesForBeatitude believer)
    (objectOfHope : ∀ p, hopesForBeatitude p → believesPossible p)
    (encouragement : hopesAsSupport believer)
    (stability : ∀ p, hopesAsSupport p → canPersevere p) :
    believesPossible believer ∧ canPersevere believer := ⟨objectOfHope believer hope, stability believer encouragement⟩

/-- II-II.4.7, ad 3. General readiness to carry out a divine command and the special virtue attending to what is owed to a superior enter at different points. -/
theorem the_special_virtue_of_obedience_presupposes_recognition_of_a_due_to_a_superior
    {P : Type}
    (specialObedience recognizesDebt recognizesSuperior : P → Prop)
    (person : P)
    (specialVirtue : specialObedience person)
    (formalAspect : ∀ p, specialObedience p → recognizesDebt p)
    (groundOfDebt : ∀ p, recognizesDebt p → recognizesSuperior p) :
    recognizesSuperior person := groundOfDebt person (formalAspect person specialVirtue)

/-- II-II.4.7, ad 4. Aquinas treats charity as supplying the connection signified by Colossians. Faith can be first yet lack the connection needed to function as foundation. -/
theorem first_position_and_connection_to_the_rest_are_two_conditions_of_a_foundation
    {V : Type}
    (firstPosition connected foundation : V → Prop)
    (unformedFaith : V)
    (priority : firstPosition unformedFaith)
    (disconnected : ¬ connected unformedFaith)
    (necessary : ∀ v, foundation v → connected v) :
    ∃ v, firstPosition v ∧ ¬ foundation v := ⟨unformedFaith, priority, fun h => disconnected (necessary unformedFaith h)⟩

/-- II-II.4.7, ad 5. Aquinas distinguishes the volition presupposed by faith from love already formed by charity, which presupposes right belief about God. -/
theorem an_antecedent_act_of_willing_does_not_imply_an_antecedent_act_of_perfected_charity
    {A : Type}
    (willing formedByCharity : A → Prop)
    (firstMotion : A)
    (preliminary : willing firstMotion)
    (notYetFormed : ¬ formedByCharity firstMotion) :
    ¬ (∀ a, willing a → formedByCharity a) := fun h => notYetFormed (h firstMotion preliminary)

/-- II-II.4.8, arg. 1. The objection compares doubt felt by the believer with assurance in what is scientifically known. -/
theorem measuring_certainty_by_absence_of_experienced_doubt_can_rank_science_above_faith
    {A : Type}
    (admitsFeltDoubt undoubted : A → Prop)
    (moreCertainToUs : A → A → Prop)
    (science faith : A)
    (knows : undoubted science)
    (movementOfDoubt : admitsFeltDoubt faith)
    (experiencedOrder : ∀ a b, undoubted a → admitsFeltDoubt b → moreCertainToUs a b) :
    moreCertainToUs science faith := experiencedOrder science faith knows movementOfDoubt

/-- II-II.4.8, arg. 2. The objection compares intellectual sight with the hearing by which Romans says faith comes. -/
theorem the_rule_preferring_vision_to_hearing_would_rank_science_above_faith_if_sources_were_ignored
    {A : Type}
    (throughVision throughHearing : A → Prop)
    (ranksHigher : A → A → Prop)
    (science faith : A)
    (vision : throughVision science)
    (hearing : throughHearing faith)
    (proposedRule : ∀ a b, throughVision a → throughHearing b → ranksHigher a b) :
    ranksHigher science faith := proposedRule science faith vision hearing

/-- II-II.4.8, arg. 3. The objection reasons from the greater perfection of understanding reached through faith to the comparative certainty of understanding. -/
theorem if_greater_manifestation_meant_greater_certainty_then_understanding_would_rank_above_faith
    {A : Type}
    (manifestsMore moreCertain : A → A → Prop)
    (understanding faith : A)
    (perfection : manifestsMore understanding faith)
    (transfer : ∀ a b, manifestsMore a b → moreCertain a b) :
    moreCertain understanding faith := transfer understanding faith perfection

/-- II-II.4.8, s. c.. Aquinas reads First Thessalonians 2 as distinguishing the word of God from merely human words and assumes the supreme certainty of that source. -/
theorem a_judgment_grounded_in_divine_testimony_inherits_its_authoritys_upper_bound_on_certainty
    {A : Type}
    (groundedInDivineWord : A → Prop)
    (betterGround : A → A → Prop)
    (faith : A)
    (thessalonians : groundedInDivineWord faith)
    (supremeGround : ∀ a b, groundedInDivineWord b → ¬ betterGround a b) :
    ∀ a, ¬ betterGround a faith := fun a => supremeGround a faith thessalonians

/-- II-II.4.8, ad 1. Aquinas attributes a believer’s hesitation to imperfect intellectual comprehension and distinguishes it from uncertainty in the ground. -/
theorem felt_doubt_can_reflect_the_knowers_limit_without_entailing_error_in_the_authority
    {A : Type}
    (limitedUnderstanding feelsDoubt fallibleSource : A → Prop)
    (act : A)
    (limitation : limitedUnderstanding act)
    (phenomenology : feelsDoubt act)
    (authority : ¬ fallibleSource act) :
    ∃ a, limitedUnderstanding a ∧ feelsDoubt a ∧ ¬ fallibleSource a := ⟨act, limitation, phenomenology, authority⟩

/-- II-II.4.8, ad 2. The reply qualifies the comparison of hearing and vision by the relative reliability of the two cognitive sources. -/
theorem hearing_a_better_informed_witness_can_outrank_an_inexperienced_persons_own_judgment
    {A : Type}
    (heard seenByOneself : A → Prop)
    (moreSecure : A → A → Prop)
    (report impression : A)
    (witness : heard report)
    (ownEstimate : seenByOneself impression)
    (unequalSources : moreSecure report impression)
    (asymmetry : ∀ a b, moreSecure a b → ¬ moreSecure b a) :
    ¬ (∀ a b, seenByOneself a → heard b → moreSecure a b) := fun h => asymmetry report impression unequalSources (h impression report ownEstimate witness)

/-- II-II.4.8, ad 3. The reply distinguishes making the object clearer from the ground on which the knower adheres to it. -/
theorem superiority_in_manifestation_need_not_transfer_to_superiority_in_firmness_of_adhesion
    {A : Type}
    (clearerThan firmerThan : A → A → Prop)
    (understanding faith : A)
    (manifestation : clearerThan understanding faith)
    (sourceOfAssent : ¬ firmerThan understanding faith) :
    ¬ (∀ a b, clearerThan a b → firmerThan a b) := fun h => sourceOfAssent (h understanding faith manifestation)

end Aquinas.UnityAndCertaintyDisputed
