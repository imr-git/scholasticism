import Scholasticism.Aquinas.FamiliarSignsAndTheOrderOfFirstFruits

namespace Aquinas.TheTwoSensesOfHeavenAndTheTwoWitnessesAtBethlehem

/-- III.36.7, arg. 1. The sermon says a new light appeared from heaven. Inferring membership in the order of celestial stars requires that every light described as from heaven belong to that order. -/
theorem the_sermons_star_shining_from_heaven_proves_membership_among_celestial_bodies_only_on_a_restricted_meaning_of_heaven
    {S : Type}
    (star : S)
    (fromHeaven celestial : S → Prop)
    (sermon : fromHeaven star)
    (sense : ∀ s, fromHeaven s → celestial s) :
    celestial star := sense _ sermon

/-- III.36.7, ad 1. The phrase birds of heaven permits heaven to refer to the air. Under this lexical example the word heaven alone does not entail reference to the stellar region. -/
theorem the_birds_of_heaven_supply_a_scriptural_case_of_heaven_naming_the_air
    {U : Type}
    (birds : U)
    (usesHeaven designatesAir designatesStellar : U → Prop)
    (psalm : usesHeaven birds ∧ designatesAir birds)
    (distinguish : ∀ u, designatesAir u → ¬ designatesStellar u) :
    (∃ u, usesHeaven u ∧ designatesAir u) ∧ ¬ (∀ u, usesHeaven u → designatesStellar u) := ⟨⟨birds,psalm⟩,fun u => distinguish _ psalm.2 (u _ psalm.1)⟩

/-- III.36.7, arg. 2. The objection argues from the real celestial angels given to the shepherds to a celestial star for the Magi under the expression language of heaven. It transfers an ontological classification by shared function. -/
theorem common_signification_as_the_language_of_heaven_yields_common_origin_only_if_every_sign_with_that_function_belongs_to_the_same_order
    {S : Type}
    (angel star : S)
    (heavenlySpeech belongsToHeavens : S → Prop)
    (angelic : heavenlySpeech angel ∧ belongsToHeavens angel)
    (stellar : heavenlySpeech star)
    (likeness : ∀ x y, heavenlySpeech x → belongsToHeavens x → heavenlySpeech y → belongsToHeavens y) :
    belongsToHeavens star := likeness _ _ angelic.1 angelic.2 stellar

/-- III.36.7, ad 2. Aquinas treats coming down as compatible with the angel’s office and incompatible with the fixed place ascribed to heavenly stars in the article. Sharing a heavenly signifying function does not give both the same rule about descent. -/
theorem the_ministry_of_a_heavenly_angel_and_the_stability_ascribed_to_a_heavenly_star_make_the_two_analogies_diverge
    {S : Type}
    (angel star : S)
    (celestialAngel celestialStar descends : S → Prop)
    (ministry : celestialAngel angel ∧ descends angel)
    (sign : descends star)
    (place : ∀ s, celestialStar s → ¬ descends s) :
    (celestialAngel angel ∧ descends angel) ∧ ¬ celestialStar star := ⟨ministry,fun membership => place _ membership sign⟩

/-- III.36.7, arg. 3. The objection adopts a scheme for signs of royal deaths and supposes the alternatives are comet and celestial star. The disjunction is needed for the positive classification once comet is ruled out. -/
theorem excluding_comets_from_signs_of_royal_birth_leaves_a_celestial_star_only_if_the_two_classes_exhaust_the_possibilities
    {S : Type}
    (star : S)
    (comet celestial indicatesBirth : S → Prop)
    (accordingToMagi : indicatesBirth star)
    (signRule : ∀ s, comet s → ¬ indicatesBirth s)
    (exhaustive : comet star ∨ celestial star) :
    celestial star := exhaustive.resolve_left (fun c => signRule _ c accordingToMagi)

/-- III.36.7, ad 3. Aquinas denies that the sign has the motion he attributes to ordinary comets and nevertheless grants a partial parallel in meaning, reading Daniel 2 about the everlasting kingdom. This distinguishes symbolic resemblance from the classification of the sign. -/
theorem sharing_an_interpretive_signification_with_comets_does_not_require_membership_among_comets
    {S : Type}
    (star : S)
    (comet regularCourse signifiesKingdoms : S → Prop)
    (appearance : ¬ regularCourse star)
    (account : ∀ s, comet s → regularCourse s)
    (daniel : signifiesKingdoms star) :
    (signifiesKingdoms star ∧ ¬ comet star) ∧ ¬ (∀ s, signifiesKingdoms s → comet s) := ⟨⟨daniel,fun c => appearance (account _ c)⟩,fun h => appearance (account _ (h _ daniel))⟩

/-- III.36.7, s. c.. The Augustinian counterauthority contrasts a newly appearing sign at the Nativity with bodies which have preserved the prescribed course from creation. The inference depends on the distinction between the two ways of appearing in this testimony. -/
theorem the_new_sign_at_a_new_birth_is_distinguished_from_the_stars_that_keep_their_course_from_the_beginning
    {S : Type}
    (sign : S)
    (inOriginalOrder newlyGiven : S → Prop)
    (new : newlyGiven sign)
    (course : ∀ s, inOriginalOrder s → ¬ newlyGiven s) :
    newlyGiven sign ∧ ¬ inOriginalOrder sign := ⟨new,fun prior => course _ prior new⟩

/-- III.36.7, co.. The disputed response uses the specific place indicated and the interrupted motion, among other features of the account. The conclusion excludes the classification assumed in its ordinary-star hypothesis. It leaves open Aquinas’s separate evaluation of a newly created sign, an angelic appearance, or another visible representation. -/
theorem discriminating_one_house_and_the_reported_stopping_of_the_sign_supply_two_distinct_tests_within_chrysostoms_argument
    {S : Type}
    (star : S)
    (ordinary indicatesHouse stopsForTravelers : S → Prop)
    (matthew : indicatesHouse star ∧ stopsForTravelers star)
    (localization : ∀ s, ordinary s → ¬ indicatesHouse s)
    (motion : ∀ s, ordinary s → ¬ stopsForTravelers s) :
    (¬ ordinary star ∧ ¬ (∀ s, stopsForTravelers s → ordinary s)) ∧ (¬ (∀ s, indicatesHouse s → ordinary s)) := by
  have excluded := Aquinas.Tertia.a_sign_with_behavior_excluded_by_ordinary_stars_is_not_an_ordinary_star S star ordinary indicatesHouse matthew.1 localization
  exact ⟨⟨excluded,fun h => motion _ (h _ matthew.2) matthew.2⟩,fun h => excluded (h _ matthew.1)⟩

/-- III.36.8, arg. 1. The objection takes the Magi’s foreign status and the designation king of the Jews. It assumes political subjection within that kingdom exhausts the grounds of reverence. -/
theorem foreigners_would_owe_no_such_reverence_to_a_king_if_allegiance_as_a_local_subject_were_its_only_ground
    {P : Type}
    (magus : P)
    (subject reveresRightly : P → Prop)
    (foreign : ¬ subject magus)
    (criterion : ∀ p, reveresRightly p → subject p) :
    ¬ reveresRightly magus := fun act => foreign (criterion _ act)

/-- III.36.8, ad 1. Augustine compares the Magi’s conduct toward previous kings with their search for Christ. Since the regional royal designation belongs to both cases, there must be some further ground for the distinction. The reply locates it in the salvation expected in worshipping him. -/
theorem the_failure_to_seek_other_jewish_kings_while_seeking_this_one_excludes_local_royalty_as_a_sufficient_explanation_of_the_magis_action
    {P : Type}
    (earlier christ : P)
    (jewishKing soughtForWorship : P → Prop)
    (prior : jewishKing earlier ∧ ¬ soughtForWorship earlier)
    (child : jewishKing christ ∧ soughtForWorship christ) :
    (∃ p, jewishKing p ∧ soughtForWorship p) ∧ ¬ (∀ p, jewishKing p → soughtForWorship p) := ⟨⟨christ,child⟩,fun rule => prior.2 (rule _ prior.1)⟩

/-- III.36.8, arg. 2. The objector applies an unrestricted rule about making an announcement under a reigning king to the Magi’s words. The assessment requires that practical rule as well as the historical setting. -/
theorem the_objection_judges_the_public_announcement_imprudent_by_assuming_every_announcement_of_another_king_during_a_reign_is_foolish
    {A : Type}
    (announcement : A)
    (whileKingLives namesAnother foolish : A → Prop)
    (herod : whileKingLives announcement)
    (magi : namesAnother announcement)
    (rule : ∀ a, whileKingLives a → namesAnother a → foolish a) :
    foolish announcement := rule _ herod magi

/-- III.36.8, ad 2. The reply reads Chrysostom on the Magi’s profession before they had seen Christ and takes it as a figure of perseverance in confession. Recognition shown through their public words therefore does not require that they already had direct sight. -/
theorem confession_in_the_presence_of_an_earthly_ruler_figures_constancy_before_the_future_king_has_been_seen
    {P : Type}
    (magus : P)
    (professes hasSeen yieldsToFear : P → Prop)
    (witness : professes magus ∧ ¬ hasSeen magus)
    (steadfast : ¬ yieldsToFear magus) :
    (professes magus ∧ ¬ yieldsToFear magus) ∧ ¬ (∀ p, professes p → hasSeen p) := ⟨⟨witness.1,steadfast⟩,fun rule => witness.2 (rule _ witness.1)⟩

/-- III.36.8, arg. 3. The objection reasons from greater certainty of the heavenly sign to the irrationality of consulting others about location. It needs a sufficiency premise in addition to the ranking of certainty. -/
theorem a_more_certain_heavenly_sign_would_make_human_testimony_pointless_only_if_it_already_resolved_the_precise_information_sought
    {S : Type}
    (star report : S)
    (moreCertain : S → S → Prop)
    (fixesLocation : S → Prop)
    (needsFurther : Prop)
    (heaven : moreCertain star report)
    (sufficiency : ∀ s r, moreCertain s r → fixesLocation s)
    (closure : fixesLocation star → ¬ needsFurther) :
    ¬ needsFurther := closure (sufficiency _ _ heaven)

/-- III.36.8, ad 3. Aquinas says the star’s interruption allowed the scriptural testimony to identify the city. The Magi can accept the sign that the child has been born and still ask where. The response directly applies the earlier reading of Micah on the ruler from Bethlehem. -/
theorem the_witness_of_micah_about_bethlehem_and_the_sign_of_the_star_can_contribute_different_information_about_one_child
    {P C : Type}
    (ruler child : P)
    (bethlehem : C)
    (comesFrom : P → C → Prop)
    (governs signOfBirth : P → Prop)
    (micah : comesFrom ruler bethlehem ∧ governs ruler)
    (identity : ruler = child)
    (star : signOfBirth child) :
    signOfBirth child ∧ comesFrom child bethlehem ∧ governs child := ⟨star,Aquinas.BethlehemNazarethAndTheMeasureOfDaylight.micahs_ruler_coming_from_bethlehem_supplies_the_place_once_the_promised_ruler_is_identified ruler child bethlehem comesFrom governs micah identity⟩

/-- III.36.8, arg. 4. The objection takes the absence of visible regal magnificence as a disqualification from receiving gifts and reverence. It requires that the designation of a king be assessed by the visible marks of one already reigning. -/
theorem gifts_to_the_infant_would_be_inappropriate_if_their_recipient_had_to_display_current_earthly_splendor
    {P : Type}
    (child : P)
    (outwardSplendor owedGifts : P → Prop)
    (appearance : ¬ outwardSplendor child)
    (restriction : ∀ p, owedGifts p → outwardSplendor p) :
    ¬ owedGifts child := fun gifts => appearance (restriction _ gifts)

/-- III.36.8, ad 4. Aquinas reads gold, incense and myrrh as kingship, divinity and mortal suffering. Gregory gives a further moral reading as wisdom, prayer and mortification. The single instance of incense distinguishes two interpretive assignments to the same material offering. -/
theorem one_offering_can_receive_a_christological_and_a_moral_interpretation_without_identifying_the_two_significations
    {G M : Type}
    (incense : G)
    (deity prayer : M)
    (christological moral : G → M)
    (worship : christological incense = deity)
    (gregory : moral incense = prayer)
    (senses : deity ≠ prayer) :
    christological incense ≠ moral incense ∧ ¬ (∀ g, christological g = moral g) := by
  have distinct : christological incense ≠ moral incense := fun eq => senses (worship.symm.trans (eq.trans gregory))
  exact ⟨distinct,fun all => distinct (all _)⟩

/-- III.36.8, s. c.. Isaiah 60 depicts nations and kings guided by light. The conclusion that the Magi did not err in this act depends on identifying this direction as divine and on the premise that it does not mislead. -/
theorem isaiahs_nations_coming_by_divine_light_supply_the_magi_as_an_instance_once_their_direction_is_attributed_to_divine_light
    {P : Type}
    (magi : P)
    (followsLight divinelyGuided erroneous : P → Prop)
    (isaiah : followsLight magi)
    (identification : ∀ p, followsLight p → divinelyGuided p)
    (guidance : ∀ p, divinelyGuided p → ¬ erroneous p) :
    divinelyGuided magi ∧ ¬ erroneous magi := ⟨identification _ isaiah,guidance _ (identification _ isaiah)⟩

end Aquinas.TheTwoSensesOfHeavenAndTheTwoWitnessesAtBethlehem
