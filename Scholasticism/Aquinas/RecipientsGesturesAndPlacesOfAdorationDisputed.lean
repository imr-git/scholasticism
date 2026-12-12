import Scholasticism.Aquinas.MeritMercyAndTheOrderOfThanksgivingDisputed
import Scholasticism.Aquinas.AdorationAndSigns

namespace Aquinas.RecipientsGesturesAndPlacesOfAdorationDisputed

/-- II-II.84.1, arg. 1. The objection cites Abraham before angels and Nathan before David. The latter supplies a narrative counterexample to reserving every such gesture to God. -/
theorem nathans_bow_before_david_shows_that_the_outward_gesture_has_a_human_recipient_in_the_narrative
    {P : Type}
    (receivesOutwardBow : P → Prop)
    (david god : P)
    (kings : receivesOutwardBow david)
    (creature : david ≠ god) :
    ¬ (∀ p, receivesOutwardBow p → p = god) := fun h => creature (h david kings)

/-- II-II.84.1, arg. 2. The objection compares adoration of majesty with religious service of the one in whom we are blessed. A distinction of predicates alone would not make their objects exclusive. -/
theorem the_contrast_between_majesty_and_beatitude_requires_that_the_two_grounds_of_reverence_be_exclusive
    {P : Type}
    (supremeMajesty sourceOfBeatitude : P → Prop)
    (god : P)
    (majesty : supremeMajesty god)
    (beatitude : sourceOfBeatitude god) :
    ¬ (∀ p, supremeMajesty p → ¬ sourceOfBeatitude p) := fun h => h god majesty beatitude

/-- II-II.84.1, arg. 3. The objection counts distinct bodily gestures at invocations of the divine persons. It reaches a plurality of worships only if different gestures demand distinct kinds of adoration. -/
theorem the_objection_from_three_genuflections_requires_a_new_kind_of_worship_for_each_gesture
    {A K : Type}
    (kindOfWorship : A → K)
    (firstBow secondBow : A)
    (gestures : firstBow ≠ secondBow)
    (assumedIndividuation : ∀ a b, kindOfWorship a = kindOfWorship b → a = b) :
    kindOfWorship firstBow ≠ kindOfWorship secondBow := fun h => gestures (assumedIndividuation firstBow secondBow h)

/-- II-II.84.1, s. c.. Aquinas cites Matthew 4 for adoration of God and exclusive service. The same divine recipient is named in both parts. -/
theorem matthews_command_joins_adoration_of_god_and_service_due_to_god_alone
    {P : Type}
    (commandedToAdore dueExclusiveService : P → Prop)
    (god : P)
    (adoration : commandedToAdore god)
    (service : dueExclusiveService god) :
    ∃ p, commandedToAdore p ∧ dueExclusiveService p := ⟨god, adoration, service⟩

/-- II-II.84.1, ad 1. The reply assigns Nathan’s bow to respect for a creature’s participated excellence. It contrasts such exterior honors with sacrifice understood as reserved to deity. -/
theorem an_outward_bow_to_david_does_not_entail_the_sacrifice_aquinas_reserves_to_god
    {P : Type}
    (receivesOutwardBow dueSacrifice : P → Prop)
    (david god : P)
    (nathan : receivesOutwardBow david)
    (creature : david ≠ god)
    (reserved : ∀ p, dueSacrifice p → p = god) :
    receivesOutwardBow david ∧ ¬ dueSacrifice david := ⟨nathan, fun h => creature (reserved david h)⟩

/-- II-II.84.1, ad 2. Aquinas takes divine majesty to comprehend every divine excellence. Being the highest good in whom humans are blessed then falls within the wider description. -/
theorem being_the_good_in_whom_one_is_blessed_can_be_included_under_divine_majesty
    {E : Type}
    (divineExcellence includedUnderMajesty : E → Prop)
    (sourceOfBeatitude : E)
    (goodness : divineExcellence sourceOfBeatitude)
    (comprehension : ∀ e, divineExcellence e → includedUnderMajesty e) :
    includedUnderMajesty sourceOfBeatitude := comprehension sourceOfBeatitude goodness

inductive InvocationGesture where
  | first | second | third
  deriving DecidableEq

/-- II-II.84.1, ad 3. Distinct exterior gestures can express a common ground of honor. -/
theorem three_distinct_genuflections_can_express_one_ground_of_divine_honor :
    ∃ groundOfHonor : InvocationGesture → Unit,
      InvocationGesture.first ≠ .second ∧ InvocationGesture.second ≠ .third ∧
      InvocationGesture.first ≠ .third ∧ ∀ a b, groundOfHonor a = groundOfHonor b :=
  ⟨fun _ => (), by decide, by decide, by decide, fun _ _ => rfl⟩

/-- II-II.84.2, arg. 1. The objection reads John 4 exclusively. Passing from the command to worship in spirit to the impossibility of bodily adoration requires that extra exclusion. -/
theorem the_johannine_objection_excludes_a_bodily_gesture_only_if_nothing_bodily_can_be_done_in_spirit
    {A : Type}
    (adoration inSpirit bodily : A → Prop)
    (john : ∀ a, adoration a → inSpirit a)
    (exclusiveReading : ∀ a, inSpirit a → ¬ bodily a) :
    ∀ a, adoration a → ¬ bodily a := fun a h => exclusiveReading a (john a h)

/-- II-II.84.2, arg. 2. The objection takes adoration’s name from oration and cites Paul on praying with mind and spirit. Its conclusion concerns what is principal. -/
theorem the_derivation_from_prayer_supports_interior_primacy_while_leaving_secondary_expression_open
    {A : Type}
    (analogousToPrayer interiorPrincipal : A → Prop)
    (adoration : A)
    (analogy : analogousToPrayer adoration)
    (likeness : ∀ a, analogousToPrayer a → interiorPrincipal a) :
    interiorPrincipal adoration := likeness adoration analogy

/-- II-II.84.2, arg. 3. The objector contrasts sensible cognition and mental access to God. The conclusion needs the sign itself to reach God by sense if it serves adoration. -/
theorem the_objection_from_sense_assumes_every_bodily_sign_must_sensibly_apprehend_the_divine_object
    {A : Type}
    (servesAdoration throughSenseReachesGod : A → Prop)
    (gesture : A)
    (limit : ¬ throughSenseReachesGod gesture)
    (necessity : ∀ a, servesAdoration a → throughSenseReachesGod a) :
    ¬ servesAdoration gesture := fun h => limit (necessity gesture h)

/-- II-II.84.2, s. c.. The contrary cites the gloss on the prohibition in Exodus 20. In mentioning appearance separately it supplies evidence for the exterior description. -/
theorem the_gloss_on_exodus_distinguishes_inward_affection_from_visible_adoration
    {A : Type}
    (visibleGesture calledAdoration : A → Prop)
    (outwardAct : A)
    (appearance : visibleGesture outwardAct)
    (gloss : calledAdoration outwardAct) :
    ∃ a, calledAdoration a ∧ visibleGesture a := ⟨outwardAct, gloss, appearance⟩

/-- II-II.84.2, ad 1. Aquinas replies that bodily adoration itself can be done in spirit through its origin and end. The outward character of the act alone cannot exclude that relation. -/
theorem an_exterior_gesture_can_proceed_from_and_be_directed_back_to_spiritual_devotion
    {A : Type}
    (bodily proceedsFromDevotion directedToDevotion inSpirit : A → Prop)
    (gesture : A)
    (externality : bodily gesture)
    (origin : proceedsFromDevotion gesture)
    (goal : directedToDevotion gesture)
    (reading : ∀ a, proceedsFromDevotion a → directedToDevotion a → inSpirit a) :
    bodily gesture ∧ inSpirit gesture := ⟨externality, reading gesture origin goal⟩

/-- II-II.84.2, ad 2. Aquinas parallels voice and prayer with gesture and adoration. Kneeling signifies human weakness before God, and prostration signifies dependence. -/
theorem bodily_humility_can_express_interior_reverence_as_spoken_words_express_inward_prayer
    {A G : Type}
    (expresses : A → G → Prop)
    (voice bow : A)
    (inwardPrayer inwardReverence : G)
    (words : expresses voice inwardPrayer)
    (gesture : expresses bow inwardReverence) :
    (∃ a, expresses a inwardPrayer) ∧ (∃ a, expresses a inwardReverence) := ⟨⟨voice, words⟩, ⟨bow, gesture⟩⟩

/-- II-II.84.2, ad 3. The reply takes sensible signs as occasions of mental movement toward God. The article’s sign theorem supplies that movement without requiring God to be the object of the bodily sense. -/
theorem the_perceived_sign_can_guide_the_mind_to_reverence_without_a_sensory_apprehension_of_god
    {S P : Type}
    (perceived evokesAttention : P → S → Prop)
    (inwardReverence : P → Prop)
    (worshipper : P)
    (gesture : S)
    (sense : perceived worshipper gesture)
    (recollection : ∀ p s, perceived p s → evokesAttention p s)
    (disposition : ∀ p s, evokesAttention p s → inwardReverence p) :
    inwardReverence worshipper := Aquinas.AdorationAndSigns.the_sensible_gesture_can_recall_the_worshipper_to_inner_reverence perceived evokesAttention inwardReverence worshipper gesture sense recollection disposition

/-- II-II.84.3, arg. 1. The objection generalizes the two sites in John 4. To infer the same of every place requires either a universal reason or an exhaustive classification beyond those two cases. -/
theorem johns_rejection_of_gerizim_and_jerusalem_as_exclusive_locations_does_not_itself_cover_every_candidate
    {L : Type}
    (necessarySite : L → Prop)
    (gerizim jerusalem : L)
    (mountain : ¬ necessarySite gerizim)
    (city : ¬ necessarySite jerusalem)
    (allByAnalogy : ∀ l, necessarySite l → necessarySite gerizim ∨ necessarySite jerusalem) :
    ∀ l, ¬ necessarySite l := fun l h => (allByAnalogy l h).elim mountain city

/-- II-II.84.3, arg. 2. The objector appeals to the divine object as present everywhere. Excluding every fitting place requires treating such fitness as divine confinement. -/
theorem the_objection_from_omnipresence_assumes_a_fitting_place_of_worship_would_confine_god
    {L : Type}
    (fittingPlace confinesGod : L → Prop)
    (unconfined : ∀ l, ¬ confinesGod l)
    (assumption : ∀ l, fittingPlace l → confinesGod l) :
    ∀ l, ¬ fittingPlace l := fun l h => unconfined l (assumption l h)

/-- II-II.84.3, arg. 3. The objection compares the tabernacle’s orientation in Exodus 26 with later practice. The inference assumes a common divine recipient determines the same physical direction. -/
theorem worship_of_the_same_god_in_both_testaments_requires_the_same_compass_direction_only_under_an_added_rule
    {R P D : Type}
    (recipient : R → P)
    (orientation : R → D)
    (oldRite newRite : R)
    (sameGod : recipient oldRite = recipient newRite)
    (uniformity : ∀ a b, recipient a = recipient b → orientation a = orientation b) :
    orientation oldRite = orientation newRite := uniformity oldRite newRite sameGod

/-- II-II.84.3, s. c.. The contrary cites Isaiah 56 and its use in John 2. The designation supports a fitting place for prayer. -/
theorem the_house_of_prayer_in_isaiah_is_a_particular_place_associated_with_prayer
    {L : Type}
    (calledHouseOfPrayer fittingPlace : L → Prop)
    (house : L)
    (isaiah : calledHouseOfPrayer house)
    (reading : ∀ l, calledHouseOfPrayer l → fittingPlace l) :
    ∃ l, calledHouseOfPrayer l ∧ fittingPlace l := ⟨house, isaiah, reading house isaiah⟩

/-- II-II.84.3, ad 1. Aquinas reads John 4 and Malachi 1 together in a Christian interpretation of liturgical history. Under that interpretation a fitting act elsewhere rules out an exclusive shrine. -/
theorem the_every_place_reading_of_malachi_removes_a_monopoly_of_worship_from_a_single_shrine
    {L : Type}
    (mayWorshipAt : L → Prop)
    (shrine elsewhere : L)
    (malachi : mayWorshipAt elsewhere)
    (differentPlace : elsewhere ≠ shrine) :
    ¬ (∀ l, mayWorshipAt l → l = shrine) := fun h => differentPlace (h elsewhere malachi)

/-- II-II.84.3, ad 2. Aquinas lists consecration, sacred signs and assembly among the grounds for a chosen place. The earlier location theorem distinguishes those grounds from the confinement of God. -/
theorem choosing_a_place_for_the_worshippers_does_not_limit_the_divine_object_to_their_location
    {A L : Type}
    (locatedAt objectConfinedTo : A → L → Prop)
    (gesture : A)
    (place : L)
    (bodily : locatedAt gesture place)
    (divine : ∀ l, ¬ objectConfinedTo gesture l) :
    ¬ (∀ a l, locatedAt a l → objectConfinedTo a l) := Aquinas.AdorationAndSigns.location_of_a_bodily_sign_does_not_locate_its_divine_object locatedAt objectConfinedTo gesture place bodily divine

/-- II-II.84.3, ad 3. The reply cites the Septuagint on the garden in the east and Christ as the rising light. Two symbolic interpretations can converge on the same orientation. -/
theorem paradise_and_the_image_of_coming_light_can_support_one_liturgical_orientation_under_distinct_readings
    {D : Type}
    (pointsTowardParadise figuresComingLight : D → Prop)
    (east : D)
    (genesis : pointsTowardParadise east)
    (christological : figuresComingLight east) :
    ∃ d, pointsTowardParadise d ∧ figuresComingLight d := ⟨east, genesis, christological⟩

end Aquinas.RecipientsGesturesAndPlacesOfAdorationDisputed
